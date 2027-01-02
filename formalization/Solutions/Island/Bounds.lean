module
public import Solutions.Scale.Range

/-! Crossing and memory return estimates for the actual finite arm at every admissible budget after one size threshold. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {P : Plan (2*n) (memory n)} {T N K : ℕ} {i : Bool}
  {z w : Film (2*n) (memory n) N}
local notation "R" => Colony.residue n d

variable {B : Board n} {ε : ℚ} {θ : Trim n}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "qK" => Hardware.β (B.apparatus ε θ) ((K:ℝ)/N)

open Scale Noise Filter
variable {κ : ℝ}

namespace Fit
variable (h : Fit B ε θ N K η) (hs : Sized (B.table.make ε θ) B.δ κ η r N)
include h hs

theorem bounds
    (ha : warm n ≤ a) (hl : a+duration n D ≤ b)
    (hw : ((b-a:ℕ):ℝ) ≤ E (2*speed D ε) N)
    (ht : b ≤ T) (hh : (T:ℝ) ≤ E (2*waitRate κ ε) N) :
    let prob := (reel h.legal N T).pr (Noise.alarm A R a b i K)
    E (-(waitRate κ ε)) N ≤ prob ∧ prob ≤ E (-(rare D ε)) N := by
  have heps : (A).ε = ε := rfl
  have hq := hs.quality T
  have hp := hs.rates.budget_pos
  have hm := hs.minor
  have hj := hs.first
  have hz := hs.force
  rw [heps] at hq hp hm hj hz
  have hf : failure A η N T ≤ E (-(3/2*waitRate κ ε)) N :=
    (le_add_of_nonneg_right (show 0 ≤ T*(2*fade A (κ^2/4) N) by unfold fade;positivity)).trans (hq hh)
  have he : failure A η N T ≤ E (-waitRate κ ε) N :=
    hf.trans (Scale.mono (by linarith) _)
  have hv : failure A η N T ≤ 1/2 * E (-(rare D ε)) N := hf.trans hm
  have hc : E (2*speed D ε) N * (2*fade A ((3*D/4)^2/4) N) ≤ 1/2 * E (-(rare D ε)) N := hj
  have hd : 2 * E (-waitRate κ ε) N ≤ cost A N D (duration n D) := hz
  have hb := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ 2*fade A ((3*D/4)^2/4) N by unfold fade;positivity)
  constructor
  · linarith [h.lower ha hl ht hs.cheap d i]
  linarith [h.upper ha (by omega : a ≤ b) ht d i]

theorem memory_return (ha : warm n ≤ a) (hu : a ≤ s) (ht : b ≤ T)
    (hb : s+Scale.guard D ε N ≤ b) (d : ℕ) (i : Bool) :
    (reel h.legal N T).pr (stall A η T K d a s b i) ≤ E (-(20*waitRate κ ε)) N := by
  obtain ⟨j,hj,hk⟩ := hs.misses
  have he : (A).ε = ε := rfl
  rw [he] at hj hk
  exact (h.repeated ha hu ht hs.rates.tiny
    ((Nat.add_le_add_left hj s).trans hb) hs.easy d i).trans hk

end Fit

end Calendar.Island
end Competing
