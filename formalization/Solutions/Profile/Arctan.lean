module
public import Solutions.Profile.Root

/-! Rational arctangent estimates by lower sums. Consecutive derivative
bounds telescope, so a single mesh width bounds the quadrature error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing.Alg

def slopeAt (x : ℝ) := 1/(1+x^2)

theorem atan_secant {x y : ℝ} (h : x < y) :
    ∃ z ∈ Set.Ioo x y, slopeAt z * (y-x) = arctan y - arctan x := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope arctan slopeAt h
    continuous_arctan.continuousOn (fun i _ => hasDerivAt_arctan i)
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩

theorem atan_le {x y : ℝ} (h : x ≤ y) : arctan y - arctan x ≤ y-x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,_,he⟩ := atan_secant h
  rw [← he]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h.le)
    (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))

theorem atan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr
      (arctan_le_arctan_iff.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact atan_le h
  rw [abs_of_nonneg (sub_nonneg.mpr (arctan_le_arctan_iff.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact atan_le h

theorem atan_bounds {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    slopeAt y*(y-x) ≤ arctan y - arctan x ∧ arctan y - arctan x ≤ slopeAt x*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,he⟩ := atan_secant h
  have hv {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : slopeAt v ≤ slopeAt u :=
    one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hu huv _))
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (hv (hx.trans hz.1.le) hz.2.le) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right (hv hx hz.1.le) (sub_nonneg.mpr h.le)⟩

def posApprox (x : ℝ) (m : ℕ) :=
  ∑ i : Fin m, slopeAt ((i.val+1:ℕ)*(x/m)) * (x/m)

theorem posApprox_bounds {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) :
    |posApprox x m - arctan x| ≤ x/m := by
  let t := x/m
  let z := fun i : ℕ => (i:ℝ)*t
  let r := fun i => slopeAt (z i)*t
  have ht : 0 ≤ t := by unfold t; positivity
  have he (i) : z (i+1) - z i = t := by unfold z;push_cast;ring
  have h (i) : r (i+1) ≤ arctan (z (i+1)) - arctan (z i) ∧
      arctan (z (i+1)) - arctan (z i) ≤ r i := by
    have hl := atan_bounds (show 0 ≤ z i by unfold z;positivity)
      (sub_nonneg.mp (ht.trans_eq (he i).symm))
    rw [he] at hl
    exact hl
  have hl := sum_le_sum (s := range m) fun i _ => (h i).1
  have hu := sum_le_sum (s := range m) fun i _ => (h i).2
  have h0 : z 0 = 0 := by simp [z]
  have hm' : z m = x := mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'
  rw [sum_range_sub (fun i => arctan (z i)),h0,hm',arctan_zero,sub_zero] at hl hu
  have hi := sum_range_sub r m
  rw [sum_sub_distrib] at hi
  have hr : r 0 = t := by simp [r,h0,slopeAt]
  have hr' : 0 ≤ r m := by unfold r slopeAt;positivity
  have hv : posApprox x m = ∑ i ∈ range m, r (i+1) :=
    Fin.sum_univ_eq_sum_range (fun i => r (i+1)) m
  rw [hv]
  change _ ≤ t
  exact abs_le.mpr (by constructor <;> linarith)

def atanApprox (x : ℝ) (m : ℕ) :=
  if 0 ≤ x then posApprox x m else 0 - posApprox (0-x) m

theorem atanApprox_bounds (x : ℝ) {m : ℕ} (hm : 0 < m) :
    |atanApprox x m - arctan x| ≤ |x|/m := by
  unfold atanApprox
  split
  next hx => rw [abs_of_nonneg hx];exact posApprox_bounds hx hm
  next hx =>
    have h := posApprox_bounds (neg_nonneg.mpr (le_of_not_ge hx)) hm
    rw [arctan_neg,sub_neg_eq_add] at h
    rw [zero_sub,zero_sub,sub_eq_add_neg,← neg_add,abs_neg,abs_of_neg (not_le.mp hx)]
    exact h

end Competing.Alg
