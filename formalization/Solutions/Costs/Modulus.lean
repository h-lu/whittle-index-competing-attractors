module
public import Solutions.Costs.Pinsker

/-! Explicit estimates on x log x, including zero cells.
The mesh estimate keeps the logarithmic factor at grid scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace Competing.Entropy

def s (x : ℝ) := x * log x
@[simp] theorem s_zero : s 0 = 0 := by simp [s]
@[simp] theorem s_one : s 1 = 0 := by simp [s]

theorem s_mul (x y : ℝ) : s (x*y) = y*s x + x*s y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold s
  rw [log_mul hx hy]
  ring

theorem s_div (x y : ℝ) : s (x/y) = (s x - x*log y)/y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold s
  rw [log_div hx hy]
  ring

theorem s_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : s x ≤ x * log y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log h hxy) hx

theorem s_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y + x - y ≤ s x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,hy.le]
  have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [log_div hy.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at t
  unfold s
  linarith

theorem s_diff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |s x - s y| ≤ (y-x) - s (y-x) := by
  have hh := sub_nonneg.mpr hxy
  have hp : 0 ≤ y := hx.trans hxy
  have hl : s (y-x) ≤ 0 := (s_le hh (by linarith : y-x ≤ 1)).trans (by simp)
  have ht := s_le hx hxy
  have hu := s_le hh (by linarith : y-x ≤ y)
  have hw : s y ≤ s x + (y-x) := by
    rcases hp.eq_or_lt with he|he
    · have : x = 0 := by linarith
      simp [this,← he]
    have h := s_tangent hx he
    unfold s
    unfold s at h
    nlinarith [log_nonpos hp hy]
  apply abs_le.mpr
  refine ⟨by linarith,?_⟩
  unfold s at *
  linarith

theorem s_abs {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |s x - s y| ≤ |x-y| - s |x-y| := by
  rcases le_total x y with hl|hl
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact s_diff hx.1 hl hy.2
  · rw [abs_sub_comm (s x),abs_of_nonneg (sub_nonneg.mpr hl)]
    exact s_diff hy.1 hl hx.2

theorem s_sqrt {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |s x - s y| ≤ 2 * √|x-y| := by
  refine (s_abs hx hy).trans ?_
  have ht' := abs_nonneg (x-y)
  generalize |x-y| = t at *
  rcases le_or_gt t 0 with ht|ht
  · rw [le_antisymm ht ht']; simp
  have h := s_tangent (sqrt_nonneg t) (by norm_num : (0:ℝ)<1)
  simp only [log_one,mul_zero,zero_add] at h
  have he : s t = 2 * √t * s (√t) := by
    simpa only [Real.mul_self_sqrt ht.le,two_mul,add_mul] using s_mul (√t) (√t)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg t),Real.mul_self_sqrt ht.le]

theorem s_mesh {x y N : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hN : 0 < N) : |s x - s y| ≤ |x-y| * log N + 1/N := by
  refine (s_abs hx hy).trans ?_
  have h := s_tangent (abs_nonneg (x-y)) (one_div_pos.mpr hN)
  rw [one_div,log_inv] at h
  rw [one_div]
  linarith

theorem log_plus {N : ℝ} (hN : 1 ≤ N) : 1/2 ≤ log (N+1) := by
  calc
    _ ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := log_le_log (by norm_num) (by linarith)

end Competing.Entropy
