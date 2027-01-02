module
public import Solutions.Timing.Intervals

/-! Polynomial envelopes for the path tolerance, signal scale and charge upper bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}


open Calendar.Relay
variable {A B H μ : ℝ} {l h₀ : ℕ}
local notation "κ" => index r N
local notation "n₁" => cut r κ
local notation "j₁" => reveal r κ
local notation "l₁" => finish r κ
local notation "u₁" => deadline r κ
local notation "b₁" => horizon r κ
local notation "H₁" => half κ
local notation "γ" => ceiling N κ
local notation "Z" => spread N n₁
local notation "Y" => amp N n₁
local notation "J" => latch r
local notation "R" => clock r
local notation "E" => error N κ
local notation "D₁" => ((2*unit r:ℕ) : ℝ)


theorem magnitudes (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ) :
    E ≤ κ*σ N ∧ Z ≤ D₁*κ*σ N ∧ Y ≤ D₁^2*κ^2*σ N ∧ σ N ≤ Y := by
  have hσ := sigma_pos hN
  have hl := sizes hr hk
  have hs := (horizon_size hr hk).1
  have h₁ : 1 ≤ (n₁:ℝ) := by exact_mod_cast hk.trans hl.1
  have h₂ : (n₁:ℝ) ≤ D₁*κ := (Nat.cast_le.mpr (hl.2.1.trans hl.2.2.1)).trans hs
  have h₃ : 1 ≤ √n₁ := by simpa using (sqrt_le_sqrt h₁)
  have h₄ : √n₁ ≤ D₁*κ := (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)⟩).trans h₂
  have h₅ : Z ≤ D₁*κ*σ N := by
    rw [spread,mul_comm];exact mul_le_mul_of_nonneg_right h₄ hσ.le
  refine ⟨?_,h₅,?_,?_⟩
  · rw [error,mul_comm];exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (root_bound _)) hσ.le
  · rw [amp_eq]
    exact (mul_le_mul h₂ h₅ (spread_pos hN (hk.trans hl.1)).le (by positivity)).trans_eq (by ring)
  rw [amp]
  exact le_mul_of_one_le_right hσ.le (one_le_mul_of_one_le_of_one_le h₁ h₃)

theorem cut_closed (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ) (ha : 0 < A)
    (hc : (100*A*(2*R)) * (κ:ℝ)^1 ≤ (2:ℝ)^H₁) :
    A*E*(2*R)^(n₁+1) ≤ 1/100 := by
  have hσ := sigma_pos hN
  have hl := clock_one r
  have h₁ := (magnitudes hr hN hk).1
  have h₂ := (calibrate hr hN).2
  rw [← clock_eq] at h₂
  have hh : n₁ + H₁ = onset r κ := by
    have ht : H₁ ≤ κ := Nat.sqrt_le_self _
    have he := sizes hr hk
    exact Nat.sub_add_cancel (ht.trans (he.1.trans he.2.1))
  have hd := hc.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ 2*R) H₁)
  have he := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ σ N * (2*R)^n₁ by have := clock_pos r;positivity)
  rw [← hh,pow_add] at h₂
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha.le)
    (pow_nonneg (by linarith : 0 ≤ 2*R) _))
  rw [pow_succ]
  linarith only [he,h₂]

theorem before (hr : 1 ≤ r) (ha : 0 < A) :
    ∀ᶠ N in atTop, A*error N (index r N)*(2*R)^(cut r (index r N)+1) ≤ 1/100 := by
  filter_upwards [eventually_gt_atTop 0,(index_large hr).eventually (eventually_ge_atTop 1),
    (index_large hr).eventually (power 1 (100*A*(2*R)))] with N hn hk hc
  exact cut_closed hr hn hk ha hc

theorem larger (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ)
    (ha : 0 < A)
    (hc : (2*C*D₁^2+21*A) ≤ (κ:ℝ)) (hd : 0 < C) :
    2*b₁*(C*root κ*Z) + 21*(A*E) ≤ γ := by
  obtain ⟨h₁,h₂,_⟩ := magnitudes hr hN hk
  have h₃ := (horizon_size hr hk).1
  have h₄ : (root κ:ℝ) ≤ κ := Nat.cast_le.mpr (root_bound _)
  have hσ := sigma_pos hN
  have h₅ : 2*b₁*(C*root κ*Z) ≤ 2*(D₁*κ)*(C*κ*(D₁*κ*σ N)) := by
    have := (spread_pos hN (hk.trans (sizes hr hk).1))
    gcongr
  have he := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (show (1:ℝ) ≤ κ by exact_mod_cast hk) (by decide : (3:ℕ) ≠ 0)) hσ.le)) ha.le
  unfold ceiling
  linarith only [h₅,he,mul_le_mul_of_nonneg_right hc (show 0 ≤ (κ:ℝ)^3*σ N by positivity)]

theorem survives (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ) (hb : 0 < B)
    (hc : ((J^4+1)/B)*(κ:ℝ)^4 ≤ (2:ℝ)^H₁) :
    γ*J^4 + γ ≤ B*Y*J^(l₁-(j₁+1)) := by
  have hl : l₁-(j₁+1) = H₁ := Nat.add_sub_cancel_left ..
  have he := (magnitudes hr hN hk).2.2.2
  have hσ := sigma_pos hN
  have hj := latch_pos r
  rw [div_mul_eq_mul_div,div_le_iff₀' hb] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (latch_large hr) H₁) hb.le)
  have ht := mul_le_mul hh he hσ.le (by positivity)
  rw [hl,ceiling]
  linarith only [ht]

theorem steady (hr : 1 ≤ r) (hN : 0 < N) (hk : 1 ≤ κ) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (hs : (8*C+21*A)/B * root κ ≤ √κ) :
    2*((l₁:ℝ)-n₁)*(C*root κ*Z)+21*(A*E) ≤ B*Y := by
  have hl := (length_window hr hk).2
  have hn := (sizes hr hk).1
  have hz := spread_pos hN (hk.trans hn)
  have hσ := sigma_pos hN
  have ht : (H₁:ℝ) ≤ √κ := (sqrt_bounds _).1
  have hu : 1 ≤ √κ := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ κ by exact_mod_cast hk)
  have h₁ : E ≤ √κ * root κ * Z := by
    have hb' : σ N ≤ Z := le_mul_of_one_le_right hσ.le
      (hu.trans (sqrt_le_sqrt (Nat.cast_le.mpr hn)))
    rw [error,mul_comm]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) hu) hb' hσ.le (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀' hb] at hs
  have hv := mul_le_mul_of_nonneg_right hs (show 0 ≤ √κ*Z by positivity)
  have he := mul_le_mul_of_nonneg_right (hl.trans (by gcongr : 4*(H₁:ℝ) ≤ 4*√κ))
    (show 0 ≤ C*root κ*Z by positivity)
  have h₂ : B*√κ*(√κ*Z) ≤ B*Y := by
    rw [amp_eq,← mul_assoc, mul_assoc B, Real.mul_self_sqrt (by positivity),
      mul_assoc]
    gcongr
  linarith only [he,hv,h₂,mul_le_mul_of_nonneg_left h₁ ha.le]

end Timing
end Competing
