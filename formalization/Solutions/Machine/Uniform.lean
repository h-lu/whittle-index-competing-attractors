module
public import Solutions.Machine.Decode

/-! One common preparation window works for every register input.
On compact regular sets the selected count eventually agrees
exactly with the integer part of the required number of ones. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Filter Topology
variable {x d : ℝ} {h s j e : ℕ} {u v : Analog}


theorem select_late {K : Set ℝ} (hk : IsCompact K) (hc : ∀ x ∈ K, x ∉ boundaries)
    (h : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ K, ∀ u, Loaded u h x →
      select s u = encoded (desired s (programAt x)) := by
  obtain ⟨d,hd,hh⟩ := far_compact hk hc
  obtain ⟨m,hm⟩ := Far.bound hd
  have ht : ∀ᶠ s in atTop, ∀ i ∈ Set.Iic m, countOnes i s = score i s :=
    (Set.finite_Iic m).eventually_all.mpr (fun i _ => count_late i)
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop h,ht,
    hl.eventually (gt_mem_nhds (show 0 < min (1/10) (d/2) by positivity))] with s hs hs' he hu
  intro x hx u hv
  have hy := hm x (hh x hx)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  exact select_exact hv (hh x hx) hd hs' ha.le (by linarith) (hy.trans hs) (he _ hy)

theorem desired_le (s e) : desired s e ≤ s := by
  rw [desired];split
  · exact Nat.zero_le _
  exact score_le ..

theorem desired_error (s e) : |(desired s e:ℝ)-s*(Tape.h e s:ℝ)| ≤ 1 := by
  rw [desired];split
  next h => simp [h,Tape.h]
  next h => exact score_close (Nat.pos_of_ne_zero h) _

theorem poly_le_exp (k : ℕ) : ∀ᶠ s : ℕ in atTop, (s+2)^k ≤ 2^s := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2^k by positivity)),
    eventually_ge_atTop 2] with s hs hs'
  have hv := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hs
  rw [one_mul,← mul_pow] at hv
  exact (Nat.pow_le_pow_left (show s+2 ≤ s*2 by omega) k).trans (by exact_mod_cast hv.le)

def repetitions (s : ℕ) := 2^(s^2)
theorem repetitions_pos (s) : 0 < repetitions s := by unfold repetitions;positivity

theorem budget_fits (k : ℕ) : ∀ᶠ s : ℕ in atTop, allowance s ^ k ≤ repetitions s := by
  filter_upwards [poly_le_exp (2*k),eventually_ge_atTop 1] with s hs hs'
  calc
    allowance s ^ k = (s+2)^((s+1)*k) := (pow_mul ..).symm
    _ ≤ (s+2)^((2*k)*s) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = ((s+2)^(2*k))^s := pow_mul ..
    _ ≤ (2^s)^s := Nat.pow_le_pow_left hs s
    _ = repetitions s := by rw [repetitions,sq, pow_mul]

def selector := prepare.choose
def chosen (s u) := selector.out (selector.atTime (s,u) (repetitions s))

theorem chosen_late {K : Set ℝ} (hk : IsCompact K) (hc : ∀ x ∈ K, x ∉ boundaries)
    (h : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ K, ∀ u, Loaded u h x →
      chosen s u = encoded (desired s (programAt x)) := by
  filter_upwards [select_late hk hc h,budget_fits prepare.choose_spec.choose] with s hs ht
  intro x hx u hu
  exact ((prepare.choose_spec.choose_spec s u).later ht).2.trans (hs x hx u hu)

end Competing.Calendar.Machine
