module
public import Solutions.Gaussian.Tests

/-! A global third-order error and a nonnegative-variance estimate for one characteristic factor. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z : Type}

open Complex

def quadPhase (x : ℝ) : ℂ := 1 + x * I - (x^2/2:ℝ)

theorem remainder_bound (x : ℝ) :
    ‖wave x - quadPhase x‖ ≤ (4 + Real.exp 1) * |x|^3 := by
  by_cases hx : |x| ≤ 1
  · have he : quadPhase x = ∑ j ∈ range 3, (x * I)^j / j.factorial := by
      norm_num [sum_range_succ,quadPhase,pow_two,Nat.factorial,mul_mul_mul_comm]
      ring_nf
      simp
      ring
    rw [he,wave]
    refine (norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
    rw [Complex.norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hx).trans
      (le_add_of_nonneg_left (by norm_num))) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [wave_norm,quadPhase]
  refine le_trans (add_le_add_right ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le ..) _)) _) ?_
  simp only [norm_one,Complex.norm_mul,norm_real,norm_I,Real.norm_eq_abs,mul_one,
    abs_of_nonneg (show 0 ≤ x^2/2 by positivity)]
  have hu : 1 ≤ |x| := (not_le.mp hx).le
  have hv := pow_le_pow_right₀ hu (by decide : 2 ≤ 3)
  have hw := pow_le_pow_right₀ hu (by decide : 1 ≤ 2)
  rw [sq_abs] at hv hw;rw [pow_one] at hw
  linarith [show 0 ≤ Real.exp 1 * |x|^3 by positivity]

def factorAt (a : ℝ) := (Real.exp (-(a/2)):ℂ)

theorem factor_norm {a} (ha : 0 ≤ a) : ‖factorAt a‖ ≤ 1 := by
  rw [factorAt,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem factor_error {a} (ha : 0 ≤ a) : |1-a/2 - Real.exp (-(a/2))| ≤ a^2 := by
  have h₀ := Real.add_one_le_exp (-(a/2))
  rw [abs_le]
  by_cases h : a/2 ≤ 1
  · have hl := Real.abs_exp_sub_one_sub_id_le (x := -(a/2)) (by rw [abs_le];constructor <;> linarith)
    constructor <;> nlinarith [(abs_le.mp hl).2]
  have hu := Real.exp_le_one_iff.mpr (show -(a/2) ≤ 0 by linarith)
  constructor <;> nlinarith

variable (μ : Chance X)

theorem single_factor {f : X → ℝ} (hz : μ.E f = 0) {a : ℝ} (ha : 0 ≤ a) :
    ‖μ.ce (fun x => wave (f x)) - factorAt a‖ ≤
      (4+Real.exp 1)*μ.E (fun x => |f x|^3) + |μ.E (fun x => f x ^ 2)-a| + a^2 := by
  let b := μ.E (fun x => f x ^ 2)
  have he : μ.ce (fun x => quadPhase (f x)) = ((1-b/2:ℝ):ℂ) := by
    simp only [quadPhase,ce_sub,ce_add,ce_const,ce_right,ce_real,hz,ofReal_zero,
      zero_mul,add_zero,μ.div,ofReal_sub,ofReal_one,b]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (μ.ce (fun x => quadPhase (f x))) _).trans ?_
  rw [← ce_sub,he,add_assoc]
  refine add_le_add ((μ.ce_norm _).trans ?_) ?_
  · rw [← μ.mul]
    exact μ.mono fun _ => remainder_bound _
  rw [factorAt,← ofReal_sub,norm_real,Real.norm_eq_abs]
  have hv := abs_sub_le (1-b/2) (1-a/2) (Real.exp (-(a/2)))
  refine hv.trans (add_le_add ?_ (factor_error ha))
  rw [show 1-b/2 - (1-a/2) = -(b-a)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change _ ≤ |b-a|
  linarith [abs_nonneg (b-a)]

end Chance
end Competing
