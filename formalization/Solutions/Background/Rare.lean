module
public import Solutions.Background.Center
public import Solutions.Chance.Rare

/-! A residual is supported on histories containing at least one reset.
The small variance estimate is uniform in every open-loop schedule. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

open Real
def limit (p : ℕ) : ℝ := 64*(p+2)
theorem one (p) : 1 ≤ limit p := by unfold limit;linarith [(Nat.cast_nonneg (α := ℝ) p)]

def altered (z : Data m p) := ∃ i ∈ range (p+2), (z i).1.dest ≠ none

theorem coordinate {X : Type} (μ : Chance X) (x : X) (f : X → ℝ) (ht : t < u) :
    (μ.series u x).E (fun z => f (z t)) = μ.E f := by
  rw [Chance.truncate _ _ (a := t+1) (f := fun z => f (z t))
    (fun _ _ h => congrArg f (h t (by omega))) ht,Chance.step]
  simp only [update_self,Chance.const]

theorem rare (h : P.Admissible) :
    (column h (p+2)).pr altered ≤ limit p * P.ε := by
  refine le_trans (Chance.many (column h (p+2)) (range (p+2)) (fun i z => (z i).1.dest ≠ none)) ?_
  have he (i) (hi : i ∈ range (p+2)) :
      (column h (p+2)).pr (fun z => (z i).1.dest ≠ none) = 64*(P.ε:ℝ) :=
    (coordinate (source h) (blank m p) (fun e : Draw m p => Chance.ind (e.1.dest ≠ none))
      (mem_range.mp hi)).trans (reset_rate h)
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,limit]
  push_cast;exact le_of_eq (by ring)

theorem zero (P : Plan m p) (a : Choices m p) (z : Data m p) (hz : ¬altered z) :
    residual P a z = 0 := by
  have hm (i) (hi : i < p+2) : (z i).1.dest = none :=
    by_contra fun hh => hz ⟨i,mem_range.mpr hi,hh⟩
  have hs (i) (hi : i < p+2) : path P a z (i+1) = pool (z i).2 := by
    induction i with
    | zero => rw [step,init,tick,hm _ hi];rfl
    | succ i ih => rw [step,ih (by omega),tick,hm _ hi];rfl
  have he (k : Age p) : adjustment P a z k = 0 := by
    have := k.isLt
    rw [adjustment,show time k = (p-k.val)+1 by unfold time;omega,hs _ (by omega)]
    change ((0:ℚ):ℝ) = 0
    simp
  rw [residual,read,sum_eq_zero (fun k _ => he k),hs _ (by omega),sub_zero]
  cases hv : (z (p+1)).2 <;> simp [readTest,above,bit]

theorem bound (a : Choices m p) (z : Data m p) (h : ∀ i k, |P.line i k| ≤ 1/4) :
    |residual P a z| ≤ limit p := by
  have hh (x : Node m p) (k) (b) : |(changeAt P k b x:ℝ)| ≤ 1 := by
    rw [← Rat.cast_abs, ← Rat.cast_one,Rat.cast_le]
    cases x with
    | ctrl i => rw [changeAt];split;norm_num;linarith [h i k]
    | _ => simp [changeAt]
  have hm : |∑ k, adjustment P a z k| ≤ (p:ℝ)+1 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => (1:ℝ))
      (fun k _ => hh _ k _)).trans ?_)
    simp [Age]
  have hr (x : Node m p) : |(readTest x:ℝ)| ≤ 1 := by unfold readTest;split <;> norm_num
  have hb (v) : |bit v| ≤ 1 := by unfold bit;split <;> norm_num
  rw [residual,read]
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add (hr _) hm)) (hb _)).trans ?_)
  unfold limit;linarith [(Nat.cast_nonneg (α := ℝ) p)]

end Background
end Competing
