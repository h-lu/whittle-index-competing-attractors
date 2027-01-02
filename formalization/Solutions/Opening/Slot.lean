module
public import Solutions.Opening.Reading

/-! Strict sign estimates in nominal controller units. A cold copy sees a weakly smaller input, even during the initial ascent. -/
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

namespace Window
variable (h : U.Window w δ β v z a b)
include h

theorem correct (ht : a ≤ t) (hu : t ≤ b)
    (ha : Active i.succ v t) (hr : Slots i.succ z t) (hi : U.circuit.group i ≠ Gate.input) :
    (B₁).raw i (z t) ≤ U.circuit.net X₁ X₂ i + (B₁).extInput i v t + 3/5 := by
  have he := Circuit.preclip (C := U.circuit) h.valid h.safe hi ha hr β
  have hv := h.input X₁ (takeLegal w δ z _ _)
  dsimp only at he
  rw [show U.circuit.inp = Gate.input from rfl] at he
  linarith [h.shiftTop ht hu i,(abs_le.mp hv).2]

theorem lower (ht : a ≤ t) (hu : t ≤ b)
    (ha : Active i.succ v t) (hr : Slots i.succ z t) (hi : U.circuit.group i ≠ Gate.input)
    (hv : heat i v t = 1) :
    U.circuit.net X₁ X₂ i + (B₁).extInput i v t - 3/5 ≤ (B₁).raw i (z t) := by
  have he := Circuit.preclip (C := U.circuit) h.valid h.safe hi ha hr β
  have hp := h.input X₁ (takeLegal w δ z _ _)
  dsimp only at he
  rw [show U.circuit.inp = Gate.input from rfl] at he
  linarith [(abs_le.mp (h.shiftSmall ht hu hv)).1,(abs_le.mp hp).1]

theorem quiet (ht : a ≤ t) (hu : t ≤ b)
    (ha : Active i.succ v t) (hr : Slots i.succ z t) (hi : U.circuit.group i ≠ Gate.input)
    (hx : U.Rest X₁) (hv : ∀ k : Step nn, residue k = slot i.succ → v (back t k) ≤ 7/10) :
    (B₁).raw i (z t) ≤ -1/4 := by
  have hp := rest h.gains (takeLegal w δ z _ _) (takeLegal (i := i) w δ z t true) hx hi
  linarith [h.correct ht hu ha hr hi,outgoing (U := U) (w := w) (δ := δ) hv]

theorem upper_guard (ht : a ≤ t) (hu : t ≤ b)
    (ha : Active i.succ v t) (hr : Slots i.succ z t) (hi : highGuard (U.circuit.group i))
    (hx : U.Holds X₁) (hv : heat i v t = 1) :
    5/4 ≤ (B₁).raw i (z t) := by
  obtain ⟨hl,he⟩ := lit_high h.gains (takeLegal w δ z _ _) hx X₂ hi
  have hn : U.circuit.group i ≠ Gate.input := by rcases hi with hi|hi|hi <;> simp [hi]
  have hz : (B₁).extInput i v t = 0 := by
    change (if ext (U.circuit.group i) then 12 else (0:ℝ)) * _ = _
    rw [he,ite_eq_right Bool.false_ne_true,zero_mul]
  linarith [h.lower ht hu ha hr hn hv]

theorem lower_guard (ht : a ≤ t) (hu : t ≤ b)
    (ha : Active i.succ v t) (hr : Slots i.succ z t) (hi : lowGuard (U.circuit.group i))
    (hx : U.Holds X₁) (hy : U.Rest X₂) :
    (B₁).raw i (z t) ≤ -1/4 := by
  obtain ⟨hl,he⟩ := lit_low h.gains (takeLegal w δ z _ _) hx hy hi
  have hn : U.circuit.group i ≠ Gate.input := by rcases hi with hi|hi|hi|hi <;> simp [hi]
  have hz : (B₁).extInput i v t = 0 := by
    change (if ext (U.circuit.group i) then 12 else (0:ℝ)) * _ = _
    rw [he,ite_eq_right Bool.false_ne_true,zero_mul]
  linarith [h.correct ht hu ha hr hn]

omit h
theorem low_read (hz : (B₁).raw i (z t) ≤ -1/4) : (B₁).gates z t i = 0 :=
  read_zero (by linarith : (B₁).raw i (z t) ≤ 0)

theorem high_read (hz : 5/4 ≤ (B₁).raw i (z t)) : (B₁).gates z t i = 1 :=
  read_one (by linarith : 1 ≤ (B₁).raw i (z t))

end Window

end Logic.Table
end Competing.Calendar
