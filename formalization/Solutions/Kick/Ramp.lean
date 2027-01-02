module
public import Solutions.Kick.Step

/-! The exact sum of all sampled delays supplies an affine lower
bound during the first two thousand marker samples. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t s : ℕ} {v : ℕ → ℝ}

theorem ticks_total (n) : ∑ k ∈ samples n, (ticks k:ℝ) = 500500*(period n:ℝ) := by
  have hv : ∑ i : Fin 1000, i.val = 499500 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  rw [← Nat.cast_sum,samples,sum_image (lagAt_inj n).injOn]
  simp only [lagAt_ticks,← sum_mul,sum_add_distrib,hv,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  push_cast
  ring

def ramp (n t : ℕ) := 1 - ((t:ℝ) - date n + blockLen n)/(1000000 * period n)

theorem ramp_le (ht : date n ≤ t + blockLen n) : ramp n t ≤ 1 := by
  have hh : (date n:ℝ) ≤ (t:ℝ) + blockLen n := by exact_mod_cast ht
  exact sub_le_self _ (div_nonneg (by linarith) (by positivity))

theorem ramp_ge (ht : t ≤ edge n) : 997/1000 ≤ ramp n t := by
  have hh : (t:ℝ) ≤ (date n:ℝ) + 2000 * period n := by exact_mod_cast ht
  have hl : 0 < (period n:ℝ) := by exact_mod_cast length_pos n
  rw [ramp,le_sub_comm,div_le_iff₀ (by positivity : (0:ℝ) < 1000000 * period n),blockLen]
  push_cast
  linarith

theorem ramp_mean (ht : span n ≤ t) (hv : ∀ s, Parent n t s → ramp n s ≤ v s) :
    ramp n t + 1/2000 ≤ mean n v t := by
  have hl : 0 < (period n:ℝ) := by exact_mod_cast length_pos n
  have hh (k) (hk : k ∈ samples n) :
      ramp n t + (ticks k:ℝ)/(1000000 * period n) ≤ v (back t k) := by
    have he : ((back t k):ℝ) + ticks k = t := by exact_mod_cast (back_bounds t k ht).2.2
    refine le_trans (le_of_eq ?_) (hv _ (back_parent ht hk))
    unfold ramp
    rw [← he];ring
  have ha := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sample_count,← sum_div,ticks_total] at ha
  have he : 500500*(period n:ℝ)/(1000000*period n) = 1001/2000 := by field_simp;ring
  rw [he] at ha
  push_cast at ha
  unfold mean;linarith

def fall (n : ℕ) (w : ℚ) (t : ℕ) := 997/1000 - ((t-edge n:ℕ):ℝ)*w

theorem fall_before (w : ℚ) (he : t ≤ edge n) : fall n w t = 997/1000 := by
  simp [fall,Nat.sub_eq_zero_of_le he]

theorem fall_step {w : ℚ} (hw : 0 < (w:ℝ)) (ht : edge n < t) (hs : s < t) :
    fall n w t + w ≤ fall n w s := by
  have hh : ((s-edge n:ℕ):ℝ) + 1 ≤ (t-edge n:ℕ) := by
    exact_mod_cast (show s-edge n+1 ≤ t-edge n by omega)
  unfold fall;linarith [mul_le_mul_of_nonneg_right hh hw.le]

end Competing.Calendar.Kick
