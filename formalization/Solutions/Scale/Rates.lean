module
public import Solutions.Scale.Reservoir

/-! Simultaneous separation of the exponents. Stronger internal margins will absorb gaps and the delayed errors. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

open Background Noise Memory Calendar
variable {m n p : ℕ} {η δ κ : ℝ} {P : Plan (2*n) (memory n)} {T : ℕ → ℕ}

open Island
def speed (δ e : ℝ) := δ^2/10000000 * e^2
def rare (δ e : ℝ) := δ^2/10*e^2
def waitRate (κ e : ℝ) := κ^2/16 * e^2
def windows (δ e : ℝ) (N : ℕ) := ⌈E (speed δ e) N⌉₊
def guard (δ e : ℝ) (N : ℕ) := ⌊√(windows δ e N:ℝ)⌋₊

structure Rates (n : ℕ) (δ κ e η r : ℝ) : Prop where
  delta : δ ∈ Set.Ioo (0:ℝ) (1/10000)
  kappa : δ < κ
  eps : 0 < e
  eta : 0 < η
  tiny : Tiny δ η r
  cheap : 10000*blockLen n*δ ≤ κ^2
  easy : 5000*blockLen n*r ≤ δ^2/10000000
  steep : κ^2*e ≤ rate (memory n) η

namespace Rates
variable (h : Rates n δ κ e η r)
include h

theorem pos : 0 < speed δ e :=
  mul_pos (div_pos (pow_pos h.delta.1 _) (by norm_num)) (pow_pos h.eps _)

theorem sparse : speed δ e < rare δ e := by
  unfold rare speed
  exact mul_lt_mul_of_pos_right (by linarith [pow_pos h.delta.1 2]) (pow_pos h.eps _)

theorem fast : 2*rare δ e < waitRate κ e := by
  have hl : 1 ≤ (blockLen n:ℝ) := by exact_mod_cast block_pos n
  have ha : 10000*δ ≤ κ^2 := by
    linarith [h.cheap,mul_le_mul_of_nonneg_right hl h.delta.1.le]
  unfold rare waitRate
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by nlinarith [h.delta.2,h.delta.1]) (pow_pos h.eps _)

theorem stable : 16*waitRate κ e ≤ rate (memory n) η*e := by
  unfold waitRate;linarith [mul_le_mul_of_nonneg_right h.steep h.eps.le]

theorem drift_cost :
    (duration n δ:ℝ)*δ^2*64 ≤ κ^2/32 := by
  have hu := duration_cost (n := n) h.delta.1 (by linarith [h.delta.2])
  linarith [mul_le_mul_of_nonneg_right hu h.delta.1.le,h.cheap,sq_nonneg κ]

theorem small_cost :
    (Island.length n δ r:ℝ)*r^2*64 ≤ δ^2/10000000/8 := by
  have hu := duration_cost (n := n) h.tiny.pos (by linarith [h.tiny.size,h.delta.2])
  have hl := duration_cost (n := n) (show 0 < δ/4 by linarith [h.delta.1]) (by linarith [h.delta.2])
  have hl' : (duration n (δ/4):ℝ)*r ≤ 3*blockLen n :=
    (mul_le_mul_of_nonneg_left (by linarith [h.tiny.size,h.tiny.pos])
      (Nat.cast_nonneg _)).trans hl
  unfold Island.length
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu h.tiny.pos.le,
    mul_le_mul_of_nonneg_right hl' h.tiny.pos.le,h.easy,sq_nonneg δ]

theorem less : 1000*speed δ e < waitRate κ e := by
  linarith [h.fast,h.pos,show rare δ e = 1000000*speed δ e by unfold speed rare;ring]

theorem window_upper : Upper (fun N => (windows δ e N:ℝ)) (speed δ e) :=
  (Upper.exp _).ceil h.pos.le

omit h in
theorem window_lower : Lower (fun N => (windows δ e N:ℝ)) (speed δ e) :=
  (Lower.exp _).ceiling

theorem guard_upper : Upper (fun N => (guard δ e N:ℝ)) (speed δ e/2) :=
  h.window_upper.root.floor

theorem guard_lower : Lower (fun N => (guard δ e N:ℝ)) (speed δ e/2) :=
  (Lower.root window_lower).floor (half_pos h.pos)

theorem large : Tendsto (guard δ e) atTop atTop :=
  h.guard_lower.nat (half_pos h.pos) (fun _ => rfl)

end Rates

end Scale
end Competing
