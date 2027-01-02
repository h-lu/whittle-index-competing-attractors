module
public import Solutions.Island.Bounds

/-! The common crossing probability, in w_N samples after a prescribed initialization. Bounds hold equally for complementary budgets. -/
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

def raw (n : ℕ) (δ e : ℝ) (N : ℕ) := period n * windows δ e N

theorem raw_lower (n : ℕ) (δ e : ℝ) :
    Lower (fun N => (raw n δ e N:ℝ)) (speed δ e) := by
  have hh := (Lower.const (Nat.cast_pos (α := ℝ) |>.mpr (length_pos n))).mul
    (Rates.window_lower (δ := δ) (e := e))
  simpa [raw] using hh

structure Scene (B : Board n) (ε : ℚ) (θ : Trim n) (κ η r : ℝ) : Prop where
  built : B.Built ε θ
  rates : Rates n (B.δ:ℝ) κ ε η r
  error : η ≤ (B.δ:ℝ)/1000
  ceiling : κ ≤ 1

namespace Scene
variable (h : Scene B ε θ κ η r)
include h

theorem legal : (A).Admissible := h.built.valid.fits.admissible h.built.slow h.built.trim
theorem fit (hn : 0 < N) (hq : |qK| ≤ D/20) : Fit B ε θ N K η :=
  ⟨h.built,hn,hq,h.rates.eta,h.error⟩

theorem raw_upper : Upper (fun N => (raw n D ε N:ℝ)) (speed D ε) := by
  simpa [raw] using (Upper.const (Nat.cast_nonneg (α := ℝ) (period n))).mul h.rates.window_upper

theorem grow : Tendsto (raw n D ε) atTop atTop :=
  (raw_lower n D ε).nat h.rates.pos (fun _ => rfl)

theorem sizes : ∀ᶠ N in atTop, Sized A D κ η r N :=
  Rates.sized (P := A) h.rates

theorem long : ∀ᶠ N in atTop, duration n D ≤ raw n D ε N ∧
    (raw n D ε N:ℝ) ≤ E (2*speed D ε) N ∧
    (↑(warm n + raw n D ε N):ℝ) ≤ E (2*waitRate κ ε) N := by
  have hh := ((Upper.const (Nat.cast_nonneg (α := ℝ) (warm n))).lift h.rates.pos.le).add h.raw_upper
  simp only [Nat.cast_add]
  exact (h.grow.eventually (eventually_ge_atTop _)).and
    ((h.raw_upper.bound (by linarith [h.rates.pos])).and
      (hh.bound (by linarith [h.rates.pos,h.rates.less])))

def prob (N K : ℕ) :=
  let b := warm n + raw n D ε N
  (reel h.legal N b).pr (test (fun _ => pool false) A (Colony.residue n 0) (warm n) b K)

theorem bounds :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, |(B.apparatus ε θ).β ((K:ℝ)/N)| ≤ D/20 →
      E (-waitRate κ ε) N ≤ h.prob N K ∧ h.prob N K ≤ E (-rare D ε) N := by
  filter_upwards [h.sizes,h.long] with N hs hh
  intro K hq
  let b := warm n + raw n D ε N
  exact (h.fit hs.large hq).bounds hs (d := 0) (i := false) le_rfl
    (Nat.add_le_add_left hh.1 _) (by simpa [b] using hh.2.1) (le_rfl : b ≤ b) hh.2.2

end Scene

end Calendar.Island
end Competing
