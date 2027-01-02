module
public import Solutions.Costs.Scalar

/-! Pinsker's inequality for the one-step action without a log-sum black box. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Competing
open Support
variable {d : ℕ} {x y : V d} {D : Arm d} {q : ℝ}

theorem kl_dual (hx : simplex x) (hy : simplex y) (hp : ∀ j, 0 < y j) (t : ℝ) :
    t*(∑ j, |x j-y j|) - t^2/2 ≤ kl x y := by
  have h (j) : t * |x j-y j| - t^2/6 * (x j+2*y j) ≤
      (if 0 < x j then x j*log (x j/y j) else 0) - x j + y j := by
    have h := Entropy.scalar (hx.1 j) (hp j) t
    rcases (hx.1 j).eq_or_lt with he|he
    · simpa [← he] using h
    · rwa [ite_eq_left he]
  have ht := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
    sum_add_distrib,sum_sub_distrib,← kl,← mass,← mass,hx.2,hy.2] at ht
  linarith

theorem mixture_tv (hx : simplex x) (q : ℝ) (v w : Transport d) :
    2*tv (∑ i, ∑ a, z q x i a • v i a) (∑ i, ∑ a, z q x i a • w i a) ≤
      ∑ i, ∑ a, z q x i a * ∑ j, |v i a j - w i a j| := by
  rw [tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [vsum_apply,PiLp.smul_apply,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (sum_le_sum (s := univ) fun j _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [abs_mul,abs_of_nonneg (priority_pos hx q i _),mul_sum]

theorem Arm.oneCost_pinsker (hD : D.Stochastic) (hP : D.positive) (q : ℝ)
    (hx : simplex x) (hy : simplex y) :
    2*tv y (D.fluid q x)^2 ≤ D.oneCost q x y := by
  obtain ⟨v,hv,he,ht⟩ := oneCost_attained hP q hx hy
  let t := 2*tv y (D.fluid q x)
  have hp : 0 ≤ t := mul_nonneg (by norm_num) (tv_nonneg ..)
  have hl := mixture_tv hx q v D.row
  rw [he,← fluid_weighted] at hl
  have hb := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (kl_dual (hv i a) (hD.2 i a) (hP i a) t) (priority_pos hx q i a)
  rw [← ht] at hb
  have aux (i a) (w : ℝ) : z q x i a * (t*w - t^2/2) =
      t*(z q x i a*w) - z q x i a*(t^2/2) := by ring
  simp only [aux,sum_sub_distrib,← sum_mul,← mul_sum,priority_total hx] at hb
  have hh : t*t ≤ _ := mul_le_mul_of_nonneg_left hl hp
  unfold t at *
  linarith

end Competing
