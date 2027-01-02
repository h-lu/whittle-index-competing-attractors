module
public import Solutions.Profile.Formula
public import Solutions.Gaussian.Distribution
public import Competing.Profile

/-! The comparison has no ties even at the degenerate endpoint weights, for the actual Gaussian in the specification. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
namespace Gauss
variable {S : Mat 2} {u : ℝ} {k : ℕ} {C : Construction k}

def lead (u : ℝ) (x : V 2) := u*|x 1| - (1-u)*|x 0|

theorem lead_cont (u) : Continuous (lead u) := by unfold lead;fun_prop

theorem no_ratio (r : ℝ) : ∀ᵐ z ∂pair, z.2/z.1 ≠ r := by
  rw [ae_iff]
  have he : {z : ℝ × ℝ | ¬z.2/z.1 ≠ r} = {z | z.2/z.1 ∈ Icc r r} := by ext;simp
  rw [he,← measureReal_eq_zero_iff,ratio_mass le_rfl,sub_self,zero_div]

theorem no_tie (hs : S.PosDef) (hu : u ∈ Icc (0:ℝ) 1) :
    ∀ᵐ x ∂multivariateGaussian 0 S, lead u x ≠ 0 := by
  have hm : MeasurableSet {x | lead u x ≠ 0} :=
    (isClosed_eq (lead_cont u) continuous_const).measurableSet.compl
  rw [← distribution hs,ae_map_iff (continuous_lift S |>.aemeasurable) hm]
  let a := (slope u - shift S) / width S
  let b := (-slope u - shift S) / width S
  filter_upwards [fst_ne,no_ratio a,no_ratio b] with z hz ha hb
  have hr : 0 < √(S 0 0) := sqrt_pos.mpr hs.diag_pos
  have hw := width_pos hs
  have hv : 0 < |lift S z 0| := abs_pos.mpr (mul_ne_zero hr.ne' hz)
  have he : lift S z 1 / lift S z 0 = shift S + width S * (z.2/z.1) := by
    change (√(S 0 0) * (shift S * z.1 + width S * z.2)) / (√(S 0 0) * z.1) = _
    rw [mul_div_mul_left _ _ hr.ne',add_div,mul_div_cancel_right₀ _ hz,mul_div_assoc]
  intro ht
  unfold lead at ht
  rcases hu.1.eq_or_lt with hh|hh
  · subst u;linarith
  have hl : |lift S z 1 / lift S z 0| = slope u := by
    rw [abs_div,slope,div_eq_div_iff hv.ne' hh.ne'];linarith
  rw [he] at hl
  rcases le_total 0 (shift S + width S * (z.2/z.1)) with h|h
  · rw [abs_of_nonneg h] at hl
    exact ha ((eq_div_iff hw.ne').mpr (by linarith))
  rw [abs_of_nonpos h] at hl
  exact hb ((eq_div_iff hw.ne').mpr (by linarith))

theorem costly (C : Construction k) (u : ℝ) :
    (multivariateGaussian 0 C.sigma).real {x | 0 < lead u x} = C.selectProb u := by
  simp only [lead,sub_pos,Construction.selectProb]

theorem returns (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1) :
    (multivariateGaussian 0 C.sigma).real {x | 0 < -lead u x} = 1-C.selectProb u := by
  let A := {x | 0 < lead u x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (lead_cont _).measurable
  have he : {x | 0 < -lead u x} =ᵐ[multivariateGaussian 0 C.sigma] Aᶜ := by
    filter_upwards [no_tie hs hu] with x hx
    change 0 < -lead u x ↔ ¬0 < lead u x
    rw [neg_pos,not_lt];exact ⟨le_of_lt,fun he => he.lt_of_ne hx⟩
  rw [measureReal_congr he,probReal_compl_eq_one_sub hm,costly]

end Gauss
end Competing
