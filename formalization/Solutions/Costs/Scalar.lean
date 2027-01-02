module
public import Solutions.Recurrence.Metric

/-! A scalar refinement of nonnegativity, with the sharp Pinsker constant
after summation. The quadratic dual variable is shared across rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace Competing.Entropy

private def gap (t : ℝ) := t * log t - t + 1 - 3/2 * (t-4 + 9/(t+2))
private def slope (t : ℝ) := log t - 3/2 + (27/2)/(t+2)^2

private theorem gap_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt gap (slope t) t := by
  have h := hasDerivAt_id' t
  have hd := (hasDerivAt_const t (9:ℝ)).div (h.add_const 2) (by dsimp; positivity)
  convert (((h.mul (hasDerivAt_log ht.ne')).sub h).add_const 1).sub
    (((h.sub_const 4).add hd).const_mul (3/2)) using 1 <;> try rfl
  unfold slope
  field_simp
  ring

private theorem slope_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt slope ((t-1)^2*(t+8)/(t*(t+2)^3)) t := by
  have h := hasDerivAt_id' t
  have hd := (hasDerivAt_const t (27/2:ℝ)).div ((h.add_const 2).pow 2) (by dsimp; positivity)
  convert ((hasDerivAt_log ht.ne').sub_const (3/2)).add hd using 1 <;> try rfl
  dsimp
  field_simp
  ring

private theorem monotone_slope : MonotoneOn slope (Set.Ioi 0) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioi 0) := slope_deriv hx
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (f' := fun t => (t-1)^2*(t+8)/(t*(t+2)^3))
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have : 0 < x := interior_subset hx
  positivity

private theorem gap_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gap t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h]; norm_num [gap]
  have hz : slope 1 = 0 := by norm_num [slope]
  have he : gap 1 = 0 := by norm_num [gap]
  rw [← he]
  rcases le_total 1 t with h₁|h₁
  · have h' : MonotoneOn gap (Set.Ici 1) := by
      have hp (x : ℝ) (hx : x ∈ Set.Ici 1) : 0 < x := one_pos.trans_le hx
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun x hx => (gap_deriv (hp x hx)).continuousAt.continuousWithinAt)
        (f' := slope) (fun x hx => (gap_deriv (hp x (interior_subset hx))).hasDerivWithinAt)
        (fun x hx => hz.symm.trans_le (monotone_slope one_pos (hp x (interior_subset hx))
          (interior_subset hx)))
    exact h' le_rfl h₁ h₁
  · have h' : AntitoneOn gap (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
        (fun x hx => (gap_deriv hx.1).continuousAt.continuousWithinAt)
        (f' := slope) (fun x hx => (gap_deriv (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx => (monotone_slope (interior_subset hx).1 one_pos (interior_subset hx).2).trans_eq hz)
    exact h' ⟨h,h₁⟩ ⟨one_pos,le_rfl⟩ h₁

theorem lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    3*(x-y)^2 / (2*(x+2*y)) ≤ x * log (x/y) - x + y := by
  have h := mul_nonneg (gap_nonneg (div_nonneg hx hy.le)) hy.le
  unfold gap at h
  have hq : 0 < x/y + 2 := by positivity
  have he : (x/y-4+9/(x/y+2))*y = (x-y)^2/(x+2*y) := by
    field_simp
    ring
  have hm : x/y*log (x/y)*y = x*log (x/y) := by field_simp
  rw [show 3*(x-y)^2 / (2*(x+2*y)) = 3/2*((x-y)^2/(x+2*y)) by rw [div_mul_div_comm],← he]
  linarith [div_mul_cancel₀ x hy.ne']

theorem scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (t : ℝ) :
    t * |x-y| - t^2/6 * (x+2*y) ≤ x * log (x/y) - x + y := by
  refine le_trans ?_ (lower hx hy)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t*(x+2*y) - 3*|x-y|),sq_abs (x-y)]

end Competing.Entropy
