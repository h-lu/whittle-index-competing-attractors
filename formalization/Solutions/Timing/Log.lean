module
public import Solutions.Timing.Grid

/-! Convert a stage-squared exponent to the exact logarithmic floor and compare that floor with fixed multiples of the inverse population. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

theorem loglog : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem stage_log :
    ∀ᶠ N : ℕ in atTop, ((stage N:ℝ)+3)^2 ≤ (32/log 2)*log (log N) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [stage_limit.eventually (eventually_ge_atTop 1),eventually_gt_atTop 2,
    loglog.eventually (eventually_ge_atTop (-log (log 2)))] with N hs hn hh
  have hp : (2:ℝ) < N := by exact_mod_cast hn
  have hl : 0 ≤ logb 2 (logb 2 N) :=
    (logb_pos (by norm_num) (by
      rw [logb,lt_div_iff₀ h₂,one_mul];exact log_lt_log (by norm_num) hp)).le
  have he : (stage N:ℝ)^2 ≤ logb 2 (logb 2 N) :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sqrt_nonneg _)) 2).trans_eq (sq_sqrt hl)
  have ha : (1:ℝ) ≤ stage N := by exact_mod_cast hs
  rw [logb,logb,log_div (log_pos (by linarith : (1:ℝ) < N)).ne' h₂.ne',le_div_iff₀ h₂] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
  have hx : ((stage N:ℝ)+3)^2 ≤ 16*(stage N:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hx h₂.le]

def fee (C : ℝ) (N : ℕ) := exp (-C*((stage N:ℝ)+3)^2)
theorem fee_pos (C N) : 0 < fee C N := exp_pos _

theorem floor (h : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, (log N)^(-a) ≤ fee C N := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C*(32/log 2),by positivity,?_⟩
  filter_upwards [stage_log,eventually_gt_atTop 1] with N he hn
  rw [fee,rpow_def_of_pos (log_pos (by exact_mod_cast hn : (1:ℝ) < N)),exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left he h.le]

theorem absorb (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, D/N ≤ fee C N := by
  obtain ⟨a,ha,hh⟩ := floor hC
  have ht := isLittleO_log_id_atTop.bound (show 0 < 1/(2*a) by positivity)
  filter_upwards [hh,(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually ht,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (2*log D)),loglog.eventually (eventually_ge_atTop 0),
    eventually_gt_atTop 1] with N hh ht hd hx hn
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  simp only [comp_apply,id,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_pos hl] at ht hd
  apply le_trans _ hh
  rw [rpow_def_of_pos hl,← log_le_log_iff (div_pos hD (by positivity)) (exp_pos _),
    log_exp,log_div hD.ne' (by positivity)]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at ht
  linarith

end Timing
end Competing
