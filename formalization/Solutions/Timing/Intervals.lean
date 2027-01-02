module
public import Solutions.Timing.Gains
public import Solutions.Observation.Window

/-! Sublinear window around the clock crossing, followed by five grid units of latch amplification and spare settling time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

def reveal (r k : ℕ) := onset r k + half k
def finish (r k : ℕ) := reveal r k + 1 + half k
def deadline (r k : ℕ) := finish r k + 5*k
def ceiling (N k : ℕ) := (k:ℝ)^4 * σ N
def spread (N n : ℕ) := σ N * √n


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


theorem amp_eq (N n : ℕ) : amp N n = n * spread N n := by unfold amp spread;ring

theorem spread_pos (hN : 0 < N) (hn : 0 < n) : 0 < spread N n :=
  mul_pos (sigma_pos hN) (by positivity)

theorem amp_pos (hN : 0 < N) (hn : 0 < n) : 0 < amp N n := by
  rw [amp_eq];exact mul_pos (by positivity) (spread_pos hN hn)

theorem grid (hr : 1 ≤ r) (hk : 4 ≤ k) :
    2*k ≤ cut r k/2 ∧ cut r k+1 ≤ reveal r k ∧ reveal r k < finish r k ∧
    finish r k ≤ deadline r k ∧ deadline r k + k ≤ horizon r k + 1 := by
  have ht : 8*k ≤ onset r k := by unfold onset;nlinarith
  have hh := Nat.sqrt_le_self k
  have hh' : 1 ≤ half k := Nat.le_sqrt.mpr (by norm_num;omega)
  unfold deadline finish reveal cut horizon half at *
  omega

theorem length_window (hr : 1 ≤ r) (hk : 1 ≤ k) :
    finish r k - (cut r k+1) = 3*half k ∧
      (finish r k:ℝ) - cut r k ≤ 4*(half k:ℝ) := by
  have ht : 8*k ≤ onset r k := by unfold onset;nlinarith
  have hh : half k ≤ k := Nat.sqrt_le_self k
  have hh' : 1 ≤ half k := Nat.le_sqrt.mpr (by norm_num;omega)
  unfold finish reveal cut
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega : half k ≤ onset r k)]
  push_cast
  linarith [show (1:ℝ) ≤ half k by exact_mod_cast hh']

theorem horizon_size (hr : 1 ≤ r) (hk : 1 ≤ κ) :
    (b₁:ℝ) ≤ D₁ * κ ∧ (b₁:ℝ)+1 ≤ (D₁+1)*κ := by
  have h : (b₁:ℝ) ≤ D₁ * κ := by exact_mod_cast ((sizes hr hk).2.2.2.trans_eq (mul_comm ..))
  exact ⟨h,by linarith [show (1:ℝ) ≤ κ by exact_mod_cast hk]⟩

theorem cut_large (hr : 1 ≤ r) : Tendsto (fun N => cut r (index r N)) atTop atTop :=
  tendsto_atTop_mono' _ (((index_large hr).eventually (eventually_ge_atTop 1)).mono
    fun _ hk => (sizes hr hk).1) (index_large hr)

theorem root_bound (k : ℕ) : root k ≤ k :=
  (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)

theorem delay_small (hr : 1 ≤ r) (C : ℝ) :
    ∀ᶠ N in atTop, C*(error N (index r N)) ≤ (spread N (cut r (index r N))) := by
  filter_upwards [(index_large hr).eventually (small_root C),
    (index_large hr).eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N he hk hN
  rw [error,spread,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he.trans (sqrt_le_sqrt (Nat.cast_le.mpr (sizes hr hk).1)))
    (sigma_pos hN).le

theorem small_error (hr : 1 ≤ r) (C : ℝ) (h : 0 < H) :
    ∀ᶠ N in atTop, C*(error N (index r N)) ≤ H*(spread N (cut r (index r N))) := by
  filter_upwards [delay_small hr (C/H)] with N hn
  rw [div_mul_eq_mul_div,div_le_iff₀' h] at hn
  exact hn

end Timing
end Competing
