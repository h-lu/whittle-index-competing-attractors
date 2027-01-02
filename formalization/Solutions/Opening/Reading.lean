module
public import Solutions.Opening.Hold

/-! Uniform reading margins at a routed slot, from the actual history of the marker and all of the physical gate copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y}
local notation "nn" => U.circuit.n
variable {i : Fin U.circuit.n} {g : Gate Y} {x y : Fin U.circuit.n → ℝ}

variable {v z : ℕ → ℝ} {w δ : ℚ} {β κ : ℝ} {a b s t u m j : ℕ}
local notation "B₁" => U.circuit.layout.board w δ
local notation "X₁" => takeAt (Board.gates B₁ z) t i.succ false
local notation "X₂" => takeAt (Board.gates B₁ z) t i.succ true
local notation "O" => rows (Board.gates B₁ z)

structure Window (U : Table Y) (w δ : ℚ) (β : ℝ) (v z : ℕ → ℝ) (a b : ℕ) : Prop where
  gains : U.Gains
  safe : (U.circuit.layout.board w δ).Safe
  valid : (U.circuit.layout.board w δ).Valid
  width : |β| ≤ w/100
  noise : ∀ t, a ≤ t → t ≤ b →
    |(U.circuit.layout.board w δ).residual β v z t| ≤ w/10000

theorem rowLegal (w δ : ℚ) (z : ℕ → ℝ) (t : ℕ) : U.Legal (rows ((U.circuit.layout.board w δ).gates z) t) :=
  fun _ => read_le _

theorem takeLegal (w δ : ℚ) (z : ℕ → ℝ) (t : ℕ) (d : Bool) :
    U.Legal (takeAt ((U.circuit.layout.board w δ).gates z) t i.succ d) :=
  fun _ => read_le _

namespace Window
variable (h : U.Window w δ β v z a b)
include h

theorem pos : 0 < (w:ℝ) := h.valid.lam

theorem input (x : Fin nn → ℝ) (hx : U.Legal x) :
    |1/2 - β/w - U.circuit.avg x Gate.input| ≤ 51/100 := by
  have hh : |β/(w:ℝ)| ≤ 1/100 := by
    rw [abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos]
    linarith [h.width]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,(mean_unit hx Gate.input).1,
    (mean_unit hx Gate.input).2]

theorem shiftTop (ht : a ≤ t) (hu : t ≤ b) (i : Fin nn) :
    (B₁).shift i v t ((B₁).residual β v z t) ≤ 1/1000 := by
  have hl : heat i v t ≤ 1 :=
    (avg_bounds (v := g₁ ∘ v) (t := t) (slot_pos i) (period_lt _) (fun _ _ => read_le _)).2
  have hf := mul_le_of_le_one_right h.valid.eta.1.le (faint_unit i v t).2
  have hη : ((B₁).η:ℝ) = w/1000000 := by rw [Schedule.η];push_cast;rfl
  rw [Board.shift,div_le_iff₀ h.valid.lam]
  change _ ≤ 1/1000 * (w:ℝ)
  linarith [neg_nonpos.mpr
    (mul_nonneg (show 0 ≤ ((B₁).level i:ℝ) by linarith [(h.valid.levels i).1]) (sub_nonneg.mpr hl)),
    (abs_le.mp (h.noise t ht hu)).2,h.pos]

theorem shiftSmall (ht : a ≤ t) (hu : t ≤ b) (hv : heat i v t = 1) :
    |(B₁).shift i v t ((B₁).residual β v z t)| ≤ 1/1000 := by
  refine (Board.shift_bound h.valid i hv (h.noise t ht hu)).trans ?_
  rw [div_le_iff₀ h.valid.lam,Schedule.η]
  change ((w/1000000:ℚ):ℝ) + (w:ℝ)/10000 ≤ 1/1000*(w:ℝ)
  push_cast;linarith [h.pos]

omit h in
theorem outgoing (hv : ∀ k : Step nn, residue k = slot i.succ → v (back t k) ≤ 7/10) :
    (B₁).extInput i v t ≤ if ext (U.circuit.group i) then 15/2 else (0:ℝ) := by
  have hp : external i v t ≤ 5/8 := by
    apply (avg_bounds (v := g₂ ∘ v) (x := 0) (t := t) (slot_pos i) (period_lt _) ?_).2
    intro k hk
    refine ⟨(read_le _).1,(min_le_right ..).trans (max_le ?_ (by norm_num))⟩
    linarith [hv k hk]
  change (if ext (U.circuit.group i) then 12 else (0:ℝ)) * external i v t ≤ _
  split <;> linarith

end Window

end Logic.Table
end Competing.Calendar
