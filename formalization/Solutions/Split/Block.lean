module
public import Solutions.Split.Escape

/-! A bound for a long priority block from the near-maximal bias
point. The only unprojected quantity is the optimal labelled bias. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing

namespace FinChain
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  (Q : FinChain Y) (S : Y → Prop)

def hits (k : ℕ) (i : Y) := ∑ j, if S j then Q.hit j k i else 0

theorem hits_le {i k} {a : ℝ} (ha : 0 ≤ a) (h : ∀ j, S j → Q.hit j k i ≤ a) :
    Q.hits S k i ≤ Fintype.card Y * a := by
  have hh (j) : (if S j then Q.hit j k i else 0) ≤ a := by split; exact h _ (by assumption); exact ha
  exact (sum_le_sum (s := univ) fun j _ => hh j).trans_eq (by simp)

theorem hits_step (k : ℕ) (i : Y) : Q.T (Q.hits S k) i ≤ Q.hits S (k+1) i := by
  simp only [apply,hits,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases h : S j
  · simp only [h,↓reduceIte,hit]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (by split; exact Q.hit_le ..; exact le_rfl) (Q.nonneg ..)
  simp [h]

theorem hits_cost {C : ℝ} (hc : 0 ≤ C) {f : Y → ℝ} (hf : ∀ i, f i ≤ C)
    (hs : ∀ i, ¬S i → f i = 0) (k : ℕ) (i : Y) : Q.T f i ≤ C * Q.hits S (k+1) i := by
  rw [apply,hits,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : S j
  · have hh := Q.hit_mono j (show 1 ≤ k+1 from Nat.succ_pos _) i
    rw [Q.hit_one] at hh
    rw [ite_eq_left h,mul_comm]
    exact mul_le_mul (hf j) hh (Q.nonneg i j) hc
  simp [h,hs j h]

theorem lift_block (P : FinChain X) (proj : X → Y)
    (hp : ∀ f i, P.T (fun x => f (proj x)) i = Q.T f (proj i))
    {g C M : ℝ} {v : X → ℝ} {f : Y → ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, f i ≤ C) (hs : ∀ i, ¬S i → f i = 0) (hn : ∀ i, 0 ≤ f i)
    (hv : ∀ x, g + v x ≤ f (proj x) + P.T v x) (hm : ∀ x, v x ≤ M)
    (k : ℕ) (x : X) :
    k*g + v x ≤ M + f (proj x) + (k:ℝ)*C*Q.hits S k (proj x) := by
  induction k generalizing x with
  | zero => simpa using le_trans (hm x) (le_add_of_nonneg_right (hn (proj x)))
  | succ k ih =>
    have hi := P.mono (f := (fun _ => (k:ℝ)*g) + v)
      (g := ((fun _ => M) + (fun x => f (proj x))) +
        (k*C:ℝ) • (fun x => Q.hits S k (proj x))) ih x
    rw [map_add,map_add,map_add,map_smul,P.const,P.const,Pi.add_apply,Pi.add_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp f,hp (Q.hits S k)] at hi
    rw [Nat.cast_succ]
    linarith [hv x,Q.hits_cost S hc hf hs k (proj x),
      mul_le_mul_of_nonneg_left (Q.hits_step S k (proj x)) (show 0 ≤ (k:ℝ)*C by positivity)]

end FinChain
namespace Arm
variable {d : ℕ} {D : Arm d} {b : Budget} {ν C L r a : ℝ} {p : V d}

theorem wChain_projection (hD : D.Stochastic) (f : Cell d b → ℝ) (x : Pop d b) :
    (labelledChain hD (topK Fin.val)).T (fun y => f (cellOf y)) x =
    (wChain hD b).T f (cellOf x) := by
  symm
  change ∑ j : Cell d b, D.countStep (counts x) (wCounts b (counts x)) j.val * f j =
    ∑ y, D.step x (topK Fin.val x) y * f (cellOf y)
  rw [← wip_counts x]
  simp_rw [← count_image,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (cellOf y)]
  · simp [cellOf]
  · intro i _ hne
    have h : counts y ≠ i.val := fun e => hne (Subtype.ext e.symm)
    simp [h]
  · simp

theorem PriceBias.block (hD : D.Standard) {ι : Initial d b} {v : Pop d b → ℝ}
    (hv : D.PriceBias ν ι v) {x : Pop d b} (hx : tv (Cell.pt (cellOf x)) p < r)
    (hm : ∀ y, v y ≤ v x + L) (hc : 0 ≤ C)
    (hf : ∀ y, simplex y → D.residualAt b.alpha ν y ≤ C)
    (hs : ∀ y, simplex y → tv y p < r → D.residualAt b.alpha ν y = 0)
    {k : ℕ} (hk : 0 < k) (ha : 0 ≤ a)
    (ht : ∀ j : Cell d b, r ≤ tv (Cell.pt j) p → (wChain hD.1 b).hit j k (cellOf x) ≤ a) :
    D.priceLoss ν ι ≤ L / k + C * (Fintype.card (Cell d b) * a) := by
  let Q := wChain hD.1 b
  let S := fun j : Cell d b => r ≤ tv (Cell.pt j) p
  let f := fun j : Cell d b => D.residualAt b.alpha ν (Cell.pt j)
  have hh := Q.lift_block S (labelledChain hD.1 (topK Fin.val)) cellOf
    (wChain_projection hD.1) (f := f) (g := D.priceLoss ν ι) hc
    (fun i => hf _ i.simplex) (fun i hi => hs _ i.simplex (lt_of_not_ge hi))
    (fun i => residualAt_nonneg hD _ _ i.simplex)
    (fun y => by unfold f; rw [← chargeCost_priority]; exact hv y (topK Fin.val y)) hm k x
  have he : f (cellOf x) = 0 := hs _ (cellOf x).simplex hx
  rw [add_comm (L / _),← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  linarith [mul_le_mul_of_nonneg_left (Q.hits_le S ha ht) (show 0 ≤ k*C by positivity)]

end Arm
end Competing
