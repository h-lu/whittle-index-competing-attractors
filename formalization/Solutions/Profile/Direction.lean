module
public import Competing.Profile
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Angular measure for the product of two independent standard normals,
using the polar change of variables and total mass to fix the constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set
open scoped Classical
namespace Competing.Gauss

abbrev pair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

def pdf (p : ℝ × ℝ) := gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2

theorem expectation (f : ℝ × ℝ → ℝ) : (∫ z, f z ∂pair) = ∫ z, pdf z * f z := by
  rw [pair,gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF ..) (measurable_gaussianPDF ..),
    ← Measure.volume_eq_prod]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF ..).comp measurable_fst).mul
      ((measurable_gaussianPDF ..).comp measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  simp only [ENNReal.toReal_mul,toReal_gaussianPDF,smul_eq_mul,pdf]

theorem radial (r θ : ℝ) : pdf (r*cos θ,r*sin θ) = pdf (r,0) := by
  simp only [pdf,gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (√(2*π))⁻¹ _ (√(2*π))⁻¹,
    ← exp_add,← exp_add]
  congr 2
  ring_nf
  linarith [congrArg (r^2*·) (sin_sq_add_cos_sq θ)]

def weight := ∫ r in Ioi (0:ℝ), r * pdf (r,0)

theorem angular {S : Set (ℝ × ℝ)} {A : Set ℝ} (hs : MeasurableSet S) (ha : MeasurableSet A)
    (h : ∀ r > (0:ℝ), ∀ θ ∈ Ioo (-π) π, (r*cos θ,r*sin θ) ∈ S ↔ θ ∈ A) :
    pair.real S = weight * volume.real (A ∩ Ioo (-π) π) := by
  rw [← integral_indicator_one hs,expectation,← integral_comp_polarCoord_symm]
  have he : (∫ p in polarCoord.target, p.1 •
      (pdf (polarCoord.symm p) * S.indicator (1 : ℝ × ℝ → ℝ) (polarCoord.symm p))) =
      ∫ p in polarCoord.target, (p.1 * pdf (p.1,0)) * A.indicator (1 : ℝ → ℝ) p.2 := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    rintro ⟨r,t⟩ ⟨hr,ht⟩
    simp only [polarCoord_symm_apply,smul_eq_mul,radial,Set.indicator,h r hr t ht,
      Pi.one_apply,mul_assoc]
  rw [he,polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod_mul (fun r => r * pdf (r,0)) (A.indicator (1 : ℝ → ℝ)),
    integral_indicator_one ha,Measure.real_def,Measure.restrict_apply ha]
  rfl

theorem weight_eq : weight = 1 / (2*π) := by
  have hh := angular (S := univ) (A := univ) MeasurableSet.univ MeasurableSet.univ
    (fun _ _ _ _ => by simp)
  rw [probReal_univ,univ_inter,volume_real_Ioo,max_eq_left (by linarith [pi_pos])] at hh
  apply (eq_div_iff (by positivity : 2*π ≠ 0)).mpr
  linarith

end Competing.Gauss
