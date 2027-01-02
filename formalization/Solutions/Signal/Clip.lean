module
public import Solutions.Signal.Residual

/-! A single error radius controls the observed upper clip, preclip and gate reading. Strict nominal margins transfer to physical interiors. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

def gain (B : Board n) (ε : ℚ) :=
  (((2*n:ℕ):ℝ)+3) / ε / B.lam

theorem gain_pos (h : B.Built ε θ) : 0 < gain B ε :=
  div_pos (div_pos (by positivity) (Rat.cast_pos.mpr h.slow.pos)) h.valid.lam

structure Close (B : Board n) (ε : ℚ) (θ : Trim n) (q : ℝ) (x : ℕ → Space n)
    (t : ℕ) (i : Fin n) (η : ℝ) : Prop where
  hi : |(B.apparatus ε θ).measured (x t) (gate i)/B.lam - 1| ≤ η
  lo : |inputs B ε θ q x t i - B.raw i ((B.apparatus ε θ).y q (x t))| ≤ η

theorem Path.close (h : Path B ε θ q x e) (ht : 0 < t) {c : ℝ}
    (hv : Ball (e t) c η) (i : Fin n) :
    Close B ε θ q x t i (gain B ε * η) := by
  have hn : 0 ≤ η := (norm_nonneg _).trans hv
  have hu := h.widths_close ht hv
  have hw : B.w (gate i) = B.lam := by rw [Board.w,B.width_gate]
  have he : gain B ε * η =
      (((2*n:ℕ):ℝ)+3)*(η/(ε:ℝ))/(B.lam:ℝ) := by unfold gain;ring
  rw [he]
  constructor
  · have hh := hu (gate i)
    rw [hw] at hh
    rw [div_sub_one h.built.valid.lam.ne',abs_div,abs_of_pos h.built.valid.lam]
    exact div_le_div_of_nonneg_right (hh.trans (le_mul_of_one_le_left
      (div_nonneg hn h.pos.le) (by linarith [Nat.cast_nonneg (α := ℝ) (2*n)]))) h.built.valid.lam.le
  change |((Y) t - Memory.tail ((s₀) t) (gate i))/B.lam - ((Y) t-B.start i)/B.lam| ≤ _
  rw [← sub_div,abs_div,abs_of_pos h.built.valid.lam,sub_sub_sub_cancel_left,abs_sub_comm,
    ← show Memory.tail B.w (gate i) = _ from B.tail_gate i,
    Memory.tail,Memory.tail,← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Empirical.sum_le (div_nonneg hn h.pos.le) hu)
    h.built.valid.lam.le

namespace Close
variable (h : Close B ε θ q x t i η)
include h

theorem reading : |X t i - B.z i ((Y) t)| ≤ η :=
  (Calendar.lipschitz ..).trans (max_le h.hi h.lo)

theorem interior (hl : η ≤ B.raw i ((Y) t)) (hu : B.raw i ((Y) t) ≤ 1-2*η) :
    X t i = Z t i := by
  change clip ((H).measured (x t) (gate i)/B.lam) (Z t i) = _
  rw [clip,max_eq_left,min_eq_right] <;> simp only [comp_apply] at *
  all_goals linarith only [hl,hu,(abs_le.mp h.hi).1,(abs_le.mp h.lo).1,(abs_le.mp h.lo).2]

theorem off (h₀ : 0 ≤ (H).measured (x t) (gate i)/B.lam)
    (hu : B.raw i ((Y) t) ≤ -η) : X t i = 0 := by
  change clip ((H).measured (x t) (gate i)/B.lam) (Z t i) = _
  rw [clip,max_eq_right,min_eq_right h₀]
  rw [comp_apply] at hu
  linarith only [hu,(abs_le.mp h.lo).2]

end Close

end Signal
end Competing
