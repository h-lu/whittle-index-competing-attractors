module
public import Solutions.Profile.Direction

/-! The ratio of two independent standard normals, including closed
endpoints. The first coordinate is nonzero almost surely. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Classical
namespace Competing.Gauss
variable {a b r t : ℝ}

def wedge (a b : ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 / p.1 ∈ Icc a b}

theorem wedge_measurable (a b : ℝ) : MeasurableSet (wedge a b) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_Icc.preimage (measurable_snd.div measurable_fst))

theorem arg_of_cos (ht : t ∈ Ioo (-π) π) (hc : 0 < cos t) :
    t ∈ Ioo (-(π/2)) (π/2) := by
  obtain ⟨h₁,h₂⟩ := ht
  constructor
  · by_contra! hh
    have he := cos_nonpos_of_pi_div_two_le_of_le (x := -t) (by linarith)
      (by linarith [pi_pos])
    rw [cos_neg] at he
    exact hc.not_ge he
  by_contra! hh
  exact hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [pi_pos]))

theorem wedge_arg (hr : 0 < r) (ht : t ∈ Ioo (-π) π) (a b : ℝ) :
    (r*cos t,r*sin t) ∈ wedge a b ↔ t ∈ Icc (arctan a) (arctan b) := by
  change 0 < r*cos t ∧ r*sin t/(r*cos t) ∈ Icc a b ↔ _
  rw [mul_div_mul_left _ _ hr.ne',← tan_eq_sin_div_cos,mul_pos_iff_of_pos_left hr]
  have he (hc : 0 < cos t) : tan t ∈ Icc a b ↔ t ∈ Icc (arctan a) (arctan b) := by
    have hh := arg_of_cos ht hc
    rw [mem_Icc,← arctan_le_arctan_iff,← arctan_le_arctan_iff (x := tan t),
      arctan_tan hh.1 hh.2]
    rfl
  constructor
  · exact fun h => (he h.1).mp h.2
  intro h
  have hc := cos_pos_of_mem_Ioo ⟨(neg_pi_div_two_lt_arctan _).trans_le h.1,
    h.2.trans_lt (arctan_lt_pi_div_two _)⟩
  exact ⟨hc,(he hc).mpr h⟩

theorem wedge_mass (h : a ≤ b) :
    pair.real (wedge a b) = 1 / (2*π) * (arctan b - arctan a) := by
  have hs : Icc (arctan a) (arctan b) ⊆ Ioo (-π) π := by
    intro t ht
    exact ⟨lt_of_lt_of_le (by linarith [neg_pi_div_two_lt_arctan a,pi_pos]) ht.1,
      lt_of_le_of_lt ht.2 (by linarith [arctan_lt_pi_div_two b,pi_pos])⟩
  rw [angular (wedge_measurable ..) measurableSet_Icc
    (fun _ hr _ ht => wedge_arg hr ht a b),weight_eq,inter_eq_left.mpr hs,volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (arctan_le_arctan_iff.mpr h))]

theorem fst_ne : ∀ᵐ p ∂pair, p.1 ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
  rw [ae_iff]
  have he : {a : ℝ × ℝ | ¬a.1 ≠ 0} = {0} ×ˢ (univ : Set ℝ) := by ext; simp
  rw [he,pair,Measure.prod_prod,measure_singleton,zero_mul]

theorem ratio_mass (h : a ≤ b) :
    pair.real {z : ℝ × ℝ | z.2/z.1 ∈ Icc a b} = (arctan b - arctan a)/π := by
  let f := Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)
  have hf : Measurable f := by unfold f;fun_prop
  have hm : pair.map f = pair := by
    unfold f pair
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_neg,neg_zero]
  have hw := wedge_measurable a b
  have he : pair.real (f ⁻¹' wedge a b) = pair.real (wedge a b) :=
    (map_measureReal_apply hf hw).symm.trans (congrArg (fun μ : Measure (ℝ × ℝ) =>
      μ.real (wedge a b)) hm)
  have hd : Disjoint (wedge a b) (f ⁻¹' wedge a b) := by
    rw [disjoint_left]
    intro z hz hz'
    have hh : 0 < -z.1 := hz'.1
    linarith [hz.1]
  have ha : {z : ℝ × ℝ | z.2/z.1 ∈ Icc a b} =ᵐ[pair] wedge a b ∪ (f ⁻¹' wedge a b) := by
    filter_upwards [fst_ne] with z hz
    rcases hz.lt_or_gt with hh|hh
    · simp [wedge,f,hh,hh.not_gt]
    simp [wedge,f,hh,hh.not_gt]
  rw [measureReal_congr ha,measureReal_union hd (hw.preimage hf),he,wedge_mass h]
  ring

end Competing.Gauss
