module
public import Solutions.Calibration.Variance
public import Solutions.Locked.Site

/-! Sum the memory effects around a periodic orbit. Each action
at t enters the direct increment at t+1 and the contribution
of word age k at t+k+2, even across multiple period boundaries. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
open Support
variable {x : V (size m p)} {u : ℝ} {t : ℕ}
open Calendar

def Repeats (A : Hardware m p) (L : ℕ) := ∀ a ⦃t u⦄, t ≡ u [MOD L] → F.row (p := p) A.ρ a t = F.row A.ρ a u

theorem nominal_shift (A : Hardware m p) (a b t) (i : Ctrl m) (k : Age p) :
    F.nominal A a b (t+(k.val+2)) (A.impulse i k) = adjust i (F.post A i a b t k) := by
  have he :
      A.effect i k (fun y => F.cov A a b (t+(k.val+2)) y (normal y)) =
      A.effect i k (fun y => F.cov A a b (t+(k.val+2)) y false) := by
    rw [Hardware.effect_apply,Hardware.effect_apply]
    rfl
  unfold Hardware.impulse adjust
  split <;> simp only [map_neg,F.nominal_array,post,Rat.cast_neg,he,neg_neg]

theorem sum_later {M : Type*} [AddCommGroup M] (n : ℕ) {f : ℕ → M} (hf : cyclic n f) (k) :
    (∑ t ∈ range (period n), f t) = ∑ t ∈ range (period n), f (t+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sum_range_succ' (fun t => f (t+k)) (period n)
    rw [sum_range_succ,hf (show period n + k ≡ 0 + k [MOD period n] by simp [Nat.ModEq])] at h
    simp only [show ∀ t : ℕ, t+1+k=t+(k+1) from fun t => by omega] at h
    exact ih.trans (add_right_cancel h)

variable {n : ℕ} {G : Screen (2*n)} {D : Hardware (2*n) (memory n)}
  {y : ℕ → ℝ}

theorem nominal_cyclic (hF : G.Repeats D (period n)) (a b) :
    cyclic n (fun t => G.nominal D a b (t+1)) := by
  intro t u he
  ext x
  simp only [nominal,LinearMap.coe_mk,AddHom.coe_mk,value,cov,hF a (he.add_right 1),
    hF b (he.add_right 1)]

theorem roll (hF : G.Repeats D (period n)) (hy : cyclic n y) (a b) (k : Step n) :
    (∑ t ∈ range (period n), G.nominal D a b (t+1)
      (D.impact k (D.feed y (t+2*Calendar.span n-(k.val+1))))) =
    ∑ t ∈ range (period n), ∑ i, D.feed y t i * adjust i (G.post D i a b t k) := by
  have hc : cyclic n (fun t => G.nominal D a b (t+1)
      (D.impact k (D.feed y (t+2*Calendar.span n-(k.val+1))))) := by
    intro t u he
    have hh := back_same (show Calendar.span n ≤ t+2*Calendar.span n by omega) (by omega)
      (he.add_right (2*Calendar.span n)) k
    change t+2*Calendar.span n-(k.val+1) ≡ u+2*Calendar.span n-(k.val+1) [MOD period n] at hh
    simp only [show G.nominal D a b (t+1) = _ from nominal_cyclic hF a b he,
      Hardware.feed,hy hh]
  rw [sum_later n hc (k.val+1)]
  refine sum_congr rfl fun t _ => ?_
  simp only [show t+(k.val+1)+2*Calendar.span n-(k.val+1) = t+2*Calendar.span n by omega,
    Hardware.feed,hy (later₂ n t),Hardware.impact,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [add_assoc,G.nominal_shift]

end Screen
end Competing.Memory.Calibration
