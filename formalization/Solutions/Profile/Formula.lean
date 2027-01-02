module
public import Solutions.Profile.Factor

/-! Explicit angular formula, valid up to and including the endpoints.
The exceptional case at zero is handled directly from the strict test. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Classical
namespace Competing.Gauss
variable {d : ℕ} {C : Construction d} {S : Mat 2} {u : ℝ}

def slope (u : ℝ) := (1-u)/u
def angle (a w u : ℝ) := if u = 0 then π/2 else arctan ((slope u-a)/w)
def chance (S : Mat 2) (u : ℝ) :=
  1 - (angle (shift S) (width S) u + angle (-shift S) (width S) u)/π

theorem outside (hs : S.PosDef) (hu : 0 < u) {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    u*|lift S z 1| ≤ (1-u)*|lift S z 0| ↔
      z.2/z.1 ∈ Icc ((-slope u - shift S)/width S) ((slope u - shift S)/width S) := by
  have hr : 0 < √(S 0 0) := sqrt_pos.mpr hs.diag_pos
  have hw := width_pos hs
  have he : lift S z 1 / lift S z 0 = shift S + width S * (z.2/z.1) := by
    change (√(S 0 0) * (shift S * z.1 + width S * z.2)) / (√(S 0 0) * z.1) = _
    rw [mul_div_mul_left _ _ hr.ne',add_div,mul_div_cancel_right₀ _ hz,mul_div_assoc]
  have hv : 0 < |lift S z 0| := abs_pos.mpr (mul_ne_zero hr.ne' hz)
  rw [← le_div_iff₀' hu,mul_div_right_comm,← div_le_iff₀ hv,← abs_div,he,abs_le,mem_Icc,
    div_le_iff₀ hw,le_div_iff₀ hw]
  unfold slope
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem chance_zero (S : Mat 2) : chance S 0 = 0 := by
  simp only [chance,angle,ite_true,add_halves,div_self pi_ne_zero,sub_self]

theorem chance_one (S : Mat 2) : chance S 1 = 1 := by
  simp [chance,angle,slope,neg_div,arctan_neg]

theorem formula (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1) :
    C.selectProb u = chance C.sigma u := by
  rcases hu.1.eq_or_lt with he|hu'
  · subst u
    have hv : {w : V 2 | (1-(0:ℝ))*|w 0| < 0*|w 1|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x => by simp
    rw [Construction.selectProb,hv,measureReal_empty,chance_zero]
  have hw := width_pos hs
  have hl : 0 ≤ slope u := div_nonneg (sub_nonneg.mpr hu.2) hu'.le
  let a := (-slope u - shift C.sigma)/width C.sigma
  let b := (slope u - shift C.sigma)/width C.sigma
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hw.le
  let A := {w : V 2 | (1-u)*|w 0| < u*|w 1|}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have he : (lift C.sigma ⁻¹' A)ᶜ =ᵐ[pair] {z | z.2/z.1 ∈ Icc a b} := by
    filter_upwards [fst_ne] with z hz
    exact not_lt.trans (outside hs hu' hz)
  change (multivariateGaussian 0 C.sigma).real A = _
  rw [← distribution hs,map_measureReal_apply (continuous_lift _).measurable hA,
    ← compl_compl (lift C.sigma ⁻¹' A),probReal_compl_eq_one_sub
      (hA.preimage (continuous_lift _).measurable).compl,measureReal_congr he,ratio_mass hab]
  have ha : a = -((slope u - -shift C.sigma)/width C.sigma) := by unfold a;ring
  rw [ha,arctan_neg,sub_neg_eq_add]
  simp only [b,chance,angle,hu'.ne',ite_false]

end Competing.Gauss
