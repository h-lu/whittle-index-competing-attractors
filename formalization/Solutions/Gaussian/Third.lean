module
public import Solutions.Innovation.Maximal
public import Solutions.Gaussian.Product

/-! A conditional third absolute moment uniform in all population sizes, quotas and states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

open Real Concentration
variable {d : ℕ} {B : ℝ}

theorem projection_bound {f : Node m p → ℝ} (hf : ∀ j, |f j| ≤ B) (x : V (size m p)) :
    |project f x| ≤ size m p * B * ‖x‖ := by
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hf spare)
  change |∑ j, x j * f (num.symm j)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (i : State (size m p)) (_ : i ∈ univ) : |x i * f (num.symm i)| ≤ ‖x‖ * B := by
    rw [abs_mul]
    exact mul_le_mul (abs_coord x i) (hf _) (abs_nonneg _) (norm_nonneg _)
  refine (sum_le_sum ht).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

def thirdConst (d : ℕ) := (d*(3/rate d))^3 * bound d

theorem third_pos (hd : 0 < d) : 0 < thirdConst d := by
  have := rate_pos hd
  exact mul_pos (by positivity) (bound_pos hd)

theorem cube (hd : 0 < d) (x : ℝ) :
    x^3 ≤ (3/rate d)^3 * exp (rate d*x^2) := by
  have hp := rate_pos hd
  have hu : rate d ≤ 3 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [rate,div_le_iff₀ (by positivity)]
    linarith
  by_cases hx : 0 ≤ x
  · have he : x ≤ 3/rate d * exp (rate d*x^2/3) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith [add_one_le_exp (rate d*x^2/3),mul_nonneg hp.le (sq_nonneg (x-1/2))]
    refine (pow_le_pow_left₀ hx he 3).trans_eq ?_
    rw [mul_pow,← exp_nat_mul]
    push_cast;ring_nf
  exact (show x^3 ≤ 0 by nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_le.mp hx).le (sq_nonneg x)]).trans (by positivity)

theorem third (h : P.Admissible) (x : Row m p b.N) {f : Node m p → ℝ}
    (hf : ∀ j, |f j| ≤ B) :
    (next h x (take b.K x)).E (fun y => |scaled P b f x y|^3) ≤
      thirdConst (size m p) * B^3 := by
  have hp := rate_pos (size_pos m p)
  have hb : 0 ≤ B := (abs_nonneg _).trans (hf spare)
  let D := ((size m p:ℝ)*(3/rate (size m p)))^3 * B^3
  have hd : 0 ≤ D := by unfold D;positivity
  rw [thirdConst,mul_right_comm _ (bound _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_bound h x) hd)
  rw [← Chance.mul]
  refine Chance.mono _ fun y => ?_
  let u := √b.N * ‖diff P b x y‖
  have he : |scaled P b f x y| ≤ (size m p:ℝ)*B*u := by
    rw [scaled,abs_mul,abs_of_pos b.sqrt_pos]
    exact (mul_le_mul_of_nonneg_left (projection_bound hf _) b.sqrt_pos.le).trans_eq
      (by unfold u;ring)
  refine (pow_le_pow_left₀ (abs_nonneg _) he 3).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (cube (size_pos m p) u) (by positivity)).trans_eq ?_
  unfold u
  rw [mul_pow (√b.N),sq_sqrt b.N_real.le,← mul_assoc (rate _)]
  ring

end Innovation
end Competing
