module
public import Solutions.Balance.Offset
public import Solutions.Balance.Scale

/-! Convert two one-sided estimates to a two-sided logarithmic floor, with a smaller fee absorbing the fixed multiplicative constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
open Chance
variable {n : ℕ} {C : Construction n} {u d : Bool}
  {L p q x s e v a z R r : ℝ}


def margin (C : Construction n) : ℝ := 1/(2*(1+(C.L:ℝ)))
def tiny (C : Construction n) : ℝ := margin C / (C.K+3)

theorem margin_pos (C : Construction n) : 0 < margin C := by unfold margin;positivity
theorem tiny_pos (C : Construction n) : 0 < tiny C :=
  div_pos (margin_pos C) (add_pos C.K_pos (by norm_num))

theorem lower_estimate (C : Construction n) (hp : 0 ≤ p) (hq : p ≤ 1) :
    2*margin C*p ≤ estimate C p := by
  have h1 : 2*margin C ≤ 1 := by
    rw [margin,← mul_div_assoc,div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) C.L]
  refine (mul_le_of_le_one_left hp h1).trans ?_
  rw [estimate,le_div_iff₀ (by positivity)]
  have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) C.L) hq
  linarith only [mul_le_mul_of_nonneg_left hh hp]

theorem upper_estimate (C : Construction n) (_hp : 0 ≤ p) (hq : p ≤ 1) :
    estimate C (1-p) ≤ 1-2*margin C*p := by
  have hu := sub_nonneg.mpr hq
  have hh : 2*margin C = 1/(1+(C.L:ℝ)) := by unfold margin;field_simp
  have hv : 2*margin C*p*(1+C.L*(1-p)) ≤ p := by
    rw [hh,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) C.L) (sq_nonneg p)]
  rw [estimate,div_le_iff₀ (by positivity)]
  linarith only [hv]

theorem squeeze (C : Construction n) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hl : sign false*(a - estimate C p) ≤ (C.K+3)*(tiny C*p))
    (hu : sign true*(a - estimate C (1-p)) ≤ (C.K+3)*(tiny C*p)) :
    margin C*p ≤ a ∧ a ≤ 1-margin C*p := by
  have he : (C.K+3)*(tiny C*p) = margin C*p := by
    rw [tiny,← mul_assoc,mul_div_cancel₀ _ (by linarith [C.K_pos] : C.K+3 ≠ 0)]
  simp only [sign,ite_true,ite_false,Bool.false_eq_true,he] at hl hu
  exact ⟨by linarith only [hl,lower_estimate C hp hq],
    by linarith only [hu,upper_estimate C hp hq]⟩

theorem log_margin (C : Construction n) {K : ℝ} (hk : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, (log N)^(-a) ≤ margin C * Timing.fee K N := by
  obtain ⟨a,ha,hu⟩ := Timing.floor (by positivity : 0 < K+1)
  refine ⟨a,ha,?_⟩
  filter_upwards [hu,(fee_zero one_pos).eventually (ge_mem_nhds (margin_pos C))] with N hn hv
  refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv (Timing.fee_pos K N).le))
  rw [Timing.fee,Timing.fee,Timing.fee,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end Balance
end Competing
