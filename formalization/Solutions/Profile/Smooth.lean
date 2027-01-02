module
public import Solutions.Profile.Formula

/-! The angle has a finite continuous derivative extension to the
endpoints. In particular the profile has no flat portion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
open scoped Classical
namespace Competing.Gauss
variable {S : Mat 2} {u w : ℝ}

def scale (a w u : ℝ) := w / (w^2*u^2 + (1-u-a*u)^2)

theorem denom_pos (hw : 0 < w) (a u : ℝ) : 0 < w^2*u^2 + (1-u-a*u)^2 := by
  by_cases hu : u = 0
  · simp [hu]
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hw) (sq_pos_of_ne_zero hu)) (sq_nonneg _)

theorem angle_deriv (a : ℝ) (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (angle a w) (-scale a w u) u := by
  have hv := ((((hasDerivAt_inv hu.ne').sub_const 1).sub_const a).div_const w).arctan
  have he : angle a w =ᶠ[𝓝 u] fun x => arctan ((x⁻¹-1-a)/w) := by
    filter_upwards [lt_mem_nhds hu] with x hx
    rw [angle,ite_eq_right hx.ne',slope,sub_div 1 x x,one_div,div_self hx.ne']
  refine (show -scale a w u = _ from ?_).symm ▸ hv.congr_of_eventuallyEq he
  unfold scale
  have hn := denom_pos hw a u
  field_simp

theorem angle_zero (a : ℝ) (hw : 0 < w) :
    ContinuousWithinAt (angle a w) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt]
  have ht : Tendsto (fun x : ℝ => x⁻¹-1-a) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (b+1+a))]
      with x hx
    linarith
  have hh := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (ht.atTop_div_const hw)
  rw [angle,ite_eq_left rfl]
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply,angle,hx.ne',ite_false,slope,sub_div,one_div,div_self hx.ne']

theorem angle_cont (a : ℝ) (hw : 0 < w) : ContinuousOn (angle a w) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl|h
  · exact (angle_zero a hw).mono Icc_subset_Ici_self
  exact (angle_deriv a hw h).continuousAt.continuousWithinAt

def density (S : Mat 2) (x : ℝ) :=
  (scale (shift S) (width S) x + scale (-shift S) (width S) x)/π

theorem density_pos (hs : S.PosDef) (x : ℝ) : 0 < density S x :=
  div_pos (add_pos (div_pos (width_pos hs) (denom_pos (width_pos hs) _ _))
    (div_pos (width_pos hs) (denom_pos (width_pos hs) _ _))) pi_pos

theorem density_cont (hs : S.PosDef) : Continuous (density S) := by
  have hc (a : ℝ) : Continuous (scale a (width S)) :=
    continuous_const.div (by fun_prop) (fun x => (denom_pos (width_pos hs) a x).ne')
  exact ((hc _).add (hc _)).div_const π

theorem chance_cont (hs : S.PosDef) : ContinuousOn (chance S) (Icc 0 1) :=
  continuousOn_const.sub (((angle_cont _ (width_pos hs)).add
    (angle_cont _ (width_pos hs))).div_const π)

theorem chance_deriv (hs : S.PosDef) (hu : 0 < u) :
    HasDerivAt (chance S) (density S u) u := by
  have hh := (((angle_deriv (shift S) (width_pos hs) hu).add
    (angle_deriv (-shift S) (width_pos hs) hu)).div_const π).const_sub 1
  unfold chance density
  convert hh using 1
  ring

end Competing.Gauss
