module
public import Solutions.Comparison.Mixing

/-! Transport the missing mass by the LP rule. The maximum over omitted columns
allows the zero coordinate of the deficit to depend on the realized population. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.FinChain

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (Q : FinChain I)

def omitColumn (n : ℕ) (z : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j => ∑ i, z i * (1 - (Q.mat^n) i j))

theorem omit_zero (z : I → ℝ) (h : ∃ i, z i = 0) :
    ∑ i, z i ≤ Q.omitColumn 0 z := by
  obtain ⟨j,hj⟩ := h
  have h0 : ∑ i, z i * (1 - (Q.mat^0) i j) = ∑ i, z i := by
    simp [mul_sub, sum_sub_distrib, Matrix.one_apply, mul_ite,hj]
  rw [← h0]
  exact le_sup' (fun k => ∑ i, z i * (1 - (Q.mat^0) i k)) (mem_univ j)

theorem omit_end {H : ℕ} {ε : ℝ} (h : ∀ i j, ε ≤ (Q.mat^H) i j)
    {z : I → ℝ} (hz : ∀ i, 0 ≤ z i) : Q.omitColumn H z ≤ (∑ i, z i) * (1-ε) := by
  unfold omitColumn
  rw [sum_mul]
  exact sup'_le _ _ fun j _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (h i j) _) (hz i)

theorem omit_step (n : ℕ) (z v e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) (h : ∀ k, v k ≤ (∑ i, z i * Q.P i k) + e k) :
    Q.omitColumn n v ≤ Q.omitColumn (n+1) z + ∑ k, e k := by
  refine sup'_le _ _ fun j _ => ?_
  let f := fun k => 1 - (Q.mat^n) k j
  have hnext (i) : ∑ k, Q.P i k * f k = 1 - (Q.mat^(n+1)) i j := by
    simp only [f,mul_sub,mul_one,sum_sub_distrib,Q.total,pow_succ' Q.mat, Matrix.mul_apply]
    rfl
  calc
    _ ≤ ∑ k, ((∑ i, z i * Q.P i k) * f k + e k) := by
        refine sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_right (h k)
          (sub_nonneg.mpr (Q.powers_le_one n k j))).trans ?_
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right (he k)
          (sub_le_self _ (Q.powers_nonneg n k j)))
    _ = (∑ i, z i * (1 - (Q.mat^(n+1)) i j)) + ∑ k, e k := by
        rw [sum_add_distrib]
        simp only [sum_mul, mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum, hnext]
    _ ≤ _ := add_le_add (le_sup' (fun k => ∑ i, z i * (1 - (Q.mat^(n+1)) i k))
      (mem_univ j)) le_rfl

variable {X : Type*} [Fintype X] {R : FinChain X} {w : X → ℝ}

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem Balanced.shift_bound (hw : R.Balanced w) (u v : X → ℝ) (E : ℝ)
    (h : ∀ x, R.T u x ≤ v x + E) :
    ∑ x, w x * u x ≤ (∑ x, w x * v x) + E := by
  rw [← hw.2.2 u]
  refine (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.1 x)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hw.2.1,one_mul]

theorem stationary_deficit (hw : R.Balanced w) (z : X → I → ℝ)
    (hz : ∀ x i, 0 ≤ z x i) (h0 : ∀ x, ∃ i, z x i = 0)
    (e : X → X → I → ℝ) (he : ∀ x y i, 0 ≤ e x y i)
    (hs : ∀ x y j, z y j ≤ (∑ i, z x i * Q.P i j) + e x y j)
    {E : ℝ} (hE : ∀ x, ∑ y, R.P x y * ∑ i, e x y i ≤ E)
    {H : ℕ} {ε : ℝ} (hε : 0 < ε) (hH : ∀ i j, ε ≤ (Q.mat^H) i j) :
    ∑ x, w x * ∑ i, z x i ≤ H * E / ε := by
  let u := fun n x => Q.omitColumn n (z x)
  have hstep (n : ℕ) (x : X) : R.T (u n) x ≤ u (n+1) x + E := by
    rw [apply]
    refine (sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left
      (Q.omit_step n (z x) (z y) (e x y) (he x y) (hs x y)) (R.nonneg x y)).trans ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, R.total, one_mul]
    exact add_le_add le_rfl (hE x)
  have hn (n : ℕ) : (∑ x, w x * ∑ i, z x i) ≤ (∑ x, w x * u n x) + n * E := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Q.omit_zero _ (h0 x)) (hw.1 x)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans ((add_le_add (hw.shift_bound _ _ _ (hstep n)) le_rfl).trans_eq (by ring))
  have ht := (hn H).trans (add_le_add (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (Q.omit_end hH (hz x)) (hw.1 x)) le_rfl)
  simp only [← mul_assoc, ← sum_mul] at ht
  rw [le_div_iff₀ hε]
  linarith

end Competing.FinChain
