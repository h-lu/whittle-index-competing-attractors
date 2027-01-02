module
public import Solutions.Capacity.Separation
public import Solutions.Memory.Mean

/-! Total variation contraction and the finite reset for reference means. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
variable {d : ℕ} {q r ρ : ℝ} {x y : V d} {Q : FinChain (State d)} {n : ℕ}
open Support

namespace FinChain

def forward (Q : FinChain (State d)) : Module.End ℝ (V d) where
  toFun x := vec fun j => ∑ i, x i * Q.P i j
  map_add' x y := by ext;simp [add_mul,sum_add_distrib]
  map_smul' a x := by ext;simp [mul_sum,mul_assoc]

theorem forward_apply (Q : FinChain (State d)) (x : V d) (j) :
    Q.forward x j = ∑ i, x i * Q.P i j := rfl

theorem clone_mean (Q : FinChain (State d)) (q : ℝ) (x : V d) :
    Q.clone.fluid q x = Q.forward x := by
  ext j
  rw [Arm.fluid_apply,forward_apply]
  refine sum_congr rfl fun i _ => ?_
  change ∑ a, z q x i a * Q.P i j = _
  rw [← sum_mul,priority_sum]

theorem forward_pow (Q : FinChain (State d)) (n : ℕ) (x : V d) (j) :
    (Q.forward^n) x j = ∑ i, x i * (Q.mat^n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,forward_apply,pow_succ]
    simp only [ih,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
    rfl

theorem forward_reset (hr : ∀ i j, (Q.mat^n) i j = y j) (hx : simplex x) :
    (Q.forward^n) x = y := by
  ext j
  rw [forward_pow]
  simp_rw [hr,← sum_mul,show ∑ i, x i = 1 from hx.2,one_mul]

def minor (Q : FinChain (State d)) (ρ : ℝ) : Prop :=
  ∃ u : State d → ℝ, (∀ i j, u j ≤ Q.P i j) ∧ ∑ j, u j = 1-ρ

theorem minor.contract (h : Q.minor ρ) (hx : simplex x) (hy : simplex y) :
    tv (Q.forward x) (Q.forward y) ≤ ρ * tv x y := by
  obtain ⟨u,hu,ht⟩ := h
  have he (j) : Q.forward x j - Q.forward y j = ∑ i, (x i - y i) * (Q.P i j - u j) := by
    simp only [forward_apply,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,show ∑ i, x i = 1 from hx.2,show ∑ i, y i = 1 from hy.2]
    ring
  have hv (j) : |Q.forward x j - Q.forward y j| ≤
      ∑ i, |x i - y i| * (Q.P i j - u j) := by
    rw [he]
    refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl (fun i _ => ?_))
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hu i j))]
  rw [tv,tv,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (sum_le_sum fun j _ => hv j).trans_eq ?_
  rw [sum_comm]
  simp_rw [← mul_sum,sum_sub_distrib,Q.total,ht,sub_sub_cancel,← sum_mul,mul_comm]

end FinChain

namespace Memory.Hardware.Legal
variable {m p : ℕ} {A : Hardware m p} (h : A.Legal)
include h

theorem contraction : h.Q.minor A.ρ := by
  refine ⟨fun j => (A.reset.coeff (num.symm j) : ℝ),fun i j => Rat.cast_le.mpr ?_,?_⟩
  · exact le_add_of_nonneg_right
      (mul_nonneg h.survive.le (Mass.plus_coeff (h.go_prob ..).1 _))
  rw [← Rat.cast_sum,Mass.reindex,h.reset_total,Hardware.ρ]
  push_cast;ring

theorem invariant_mean : h.Q.forward A.π = A.π := by ext j;exact h.invariant j

end Memory.Hardware.Legal
end Competing
