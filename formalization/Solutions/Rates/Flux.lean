module
public import Solutions.Rates.Avoid

/-! A cut bound using truncated hitting potentials. This proves the
comparison needed for tree costs without an infinite-time trace matrix.
A cut is allowed to count a grid point more than once in its labels. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] (Q : FinChain X) (S B : X → Prop)

def first : ℕ → X → ℝ
  | 0, x => if B x then 1 else 0
  | t+1, x => if B x then 1 else if S x then 0 else Q.T (first t) x

theorem first_eq {x} (h : B x) (t : ℕ) : Q.first S B t x = 1 := by
  cases t <;> simp [first,h]

theorem first_zero {x} (h : S x) (h' : ¬B x) (t : ℕ) : Q.first S B t x = 0 := by
  cases t <;> simp [first,h,h']

theorem first_unit (t : ℕ) : 0 ≤ Q.first S B t ∧ Q.first S B t ≤ fun _ => 1 := by
  induction t with
  | zero =>
    constructor <;> intro x <;> rw [first] <;> split <;> first | exact le_rfl | exact zero_le_one
  | succ t ih =>
    have h1 : 0 ≤ Q.T (Q.first S B t) := (map_zero Q.T).symm.le.trans (Q.mono ih.1)
    have h2 := (Q.mono ih.2).trans_eq (Q.const 1)
    constructor <;> intro x <;> rw [first] <;> split_ifs <;>
      first | exact le_rfl | exact zero_le_one | exact h1 x | exact h2 x

theorem first_diff (t : ℕ) : Q.first S B (t+1) - Q.first S B t ≤ Q.avoid S t := by
  induction t with
  | zero =>
    exact fun x => (sub_le_self _ ((Q.first_unit S B 0).1 x)).trans ((Q.first_unit S B 1).2 x)
  | succ t ih =>
    intro x
    by_cases hb : B x
    · rw [Pi.sub_apply,Q.first_eq S B hb,Q.first_eq S B hb,sub_self]
      exact Q.avoid_nonneg S _ x
    by_cases hs : S x
    · rw [Pi.sub_apply,Q.first_zero S B hs hb,Q.first_zero S B hs hb,sub_self]
      exact Q.avoid_nonneg S _ x
    have h := Q.mono ih x
    rw [map_sub,Pi.sub_apply] at h
    rw [Pi.sub_apply,first,ite_eq_right hb,ite_eq_right hs]
    conv_lhs => rhs; rw [first,ite_eq_right hb,ite_eq_right hs]
    rwa [avoid,ite_eq_right hs]

theorem first_hit [DecidableEq X] (t : ℕ) (x) :
    Q.T (Q.first S B t) x ≤ ∑ y, if B y then Q.hit y (t+1) x else 0 := by
  induction t generalizing x with
  | zero => simp [apply,first,mul_ite]
  | succ t ih =>
    let v := fun y i => if i = y then 1 else Q.hit y (t+1) i
    have hv (y i) : Q.hit y (t+1) i ≤ v y i := by
      unfold v
      split
      · exact Q.hit_le ..
      exact le_rfl
    have hh (i) : Q.first S B (t+1) i ≤ ∑ y, if B y then v y i else 0 := by
      have hl (y : X) : 0 ≤ if B y then v y i else 0 := by
        split
        · exact (Q.hit_nonneg ..).trans (hv _ _)
        exact le_rfl
      rw [first]
      split
      next hi =>
        exact le_trans (le_of_eq (by simp [hi,v] : (1:ℝ) = if B i then v i i else 0))
          (single_le_sum (fun j _ => hl j) (mem_univ i))
      split
      · exact sum_nonneg fun y _ => hl y
      exact (ih i).trans (sum_le_sum fun y _ => by split; exact hv y i; exact le_rfl)
    refine (Q.mono hh x).trans ?_
    simp only [apply,mul_sum]
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    by_cases h : B y <;> simp [h,v,hit]

variable {Q S B} {μ : X → ℝ} [DecidableEq X]

theorem Balanced.cut (h : Q.Balanced μ) {x y : X} (hx : B x) (hy : S y) (hy' : ¬ B y)
    {t : ℕ} {P L : ℝ} (hp : 0 ≤ P) (hl : 0 ≤ L) (ht : ∀ i, Q.avoid S t i ≤ L)
    (bound : ∀ i, S i → ¬ B i → ∀ j, B j → μ i * Q.hit j (t+1) i ≤ P)
    (n : ℕ) :
    μ x * Q.hit y n x ≤ n * ((Fintype.card X : ℝ)^2 * P + L) := by
  let f := Q.first S B t
  let r := fun i => max (f i - Q.T f i) 0
  let u : X → ℝ := (fun _ => 1) - f
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr ((Q.first_unit S B t).2 i)
  have hg (i) : Q.T u i ≤ u i + r i := by
    unfold u
    rw [map_sub,Q.const,Pi.sub_apply,Pi.sub_apply]
    unfold r
    linarith [le_max_left (f i - Q.T f i) 0]
  have hu1 : u x = 0 := by simp [u,f,Q.first_eq S B hx]
  have hu2 : u y = 1 := by simp [u,f,Q.first_zero S B hy hy']
  refine (h.drift hu (fun i => le_max_right _ _) hg hu1 hu2 n).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hi (i) : μ i * r i + μ i * Q.T f i ≤ μ i * f i + Fintype.card X * P + μ i * L := by
    have hh : μ i * Q.T f i ≤ μ i * f i + Fintype.card X * P + μ i * L := by
      by_cases hb : B i
      · have he : f i = 1 := Q.first_eq S B hb t
        have hn : Q.T f i ≤ 1 := ((Q.mono (Q.first_unit S B t).2).trans_eq (Q.const 1)) i
        rw [he]
        linarith [mul_le_mul_of_nonneg_left hn (h.1 i),mul_nonneg (h.1 i) hl,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) hp]
      by_cases hs : S i
      · have hm := mul_le_mul_of_nonneg_left (Q.first_hit S B t i) (h.1 i)
        rw [mul_sum] at hm
        have hj (j : X) : μ i * (if B j then Q.hit j (t+1) i else 0) ≤ P := by
          split
          · exact bound i hs hb j (by assumption)
          simpa
        have hc := (hm.trans (sum_le_sum fun j _ => hj j))
        rw [sum_const,card_univ,nsmul_eq_mul] at hc
        rw [show f i = 0 from Q.first_zero S B hs hb t]
        linarith [mul_nonneg (h.1 i) hl]
      have hm := (Q.first_diff S B t i).trans (ht i)
      rw [Pi.sub_apply,first,ite_eq_right hb,ite_eq_right hs] at hm
      change Q.T f i - f i ≤ _ at hm
      linarith [mul_le_mul_of_nonneg_left hm (h.1 i),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) hp]
    unfold r
    rw [mul_max_of_nonneg _ _ (h.1 i),← max_add_add_right]
    apply max_le
    · rw [mul_sub,sub_add_cancel]
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (h.1 i) hl))
    simpa using hh
  have ht' := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h.2.2,← sum_mul _ μ L,h.2.1,
    one_mul,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← sq] at ht'
  linarith

end Competing.FinChain
