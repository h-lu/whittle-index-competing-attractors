module
public import Solutions.Relay.Origin

/-! During a paired course every receiver reads the ordinary and cross rows at the specified lags. At a marker the feedback comes from just the preceding fire slot. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

namespace Course
variable (h : Course U w δ β y T)
include h

theorem routed {z : Label nn} (ht : 2*S ≤ t) (hb : t ≤ T) (he : t ≡ slot z [MOD H]) :
    Active z v t ∧ Slots z y t := by
  constructor
  · intro k hv
    have hh := back_bounds t k (by omega)
    have ha := h.support (back t k) (by omega) ((read_le _).1.lt_of_ne hv.symm)
    exact ha.add_left_cancel (by rw [zero_add];exact
      (reached (k := k) (by omega : S ≤ t)).reduce.symm.trans he)
  intro k hy
  have hh := back_bounds t k (by omega)
  obtain ⟨l,j,hl,hv⟩ := h.high (back t k) (by omega) (by omega) hy
  have hu := back_bounds (back t k) l (by omega)
  have ha := h.support (back (back t k) l) (by omega) (by linarith)
  have hr := reached (k := l) (by omega : S ≤ back t k)
  rw [hl] at hr
  exact ⟨j,ha.add_left_cancel (by rw [zero_add];exact
    (shrink (anchored (by omega) hr)).symm.trans he)⟩

theorem direct (ht : 2*S ≤ t) (hb : t+H ≤ T) (he : t ≡ 0 [MOD H]) (i : Fin nn) :
    Active i.succ v (t+slot i.succ) ∧ Slots i.succ y (t+slot i.succ) :=
  h.routed (by omega) (by have := slot_lt i.succ;omega) (by simpa using he.add_right (slot i.succ))

theorem slot_eq (ht : 2*S ≤ t) (hb : t+H ≤ T) (he : t ≡ 0 [MOD H])
    (hi : (C).group i ≠ input) :
    (B).raw i (y (t+slot i.succ)) =
      (C).net (O (t-L)) (O (t-L-H)) i + (B).extInput i v (t+slot i.succ) +
      (B).shift i v (t+slot i.succ) ((B).residual β v y (t+slot i.succ)) +
      1/2 - β/w - (C).avg (O (t-L)) input := by
  have hu : L+H ≤ t := by unfold span period at *;omega
  obtain ⟨ha,hr⟩ := h.direct ht hb he i
  have hw := Circuit.preclip h.win.valid h.win.safe (show (C).group i ≠ (C).inp from hi) ha hr β
  have hf (d : Bool) : takeAt G (t+slot i.succ) i.succ d = O (t-L-lift nn d) := by
    simpa only [Nat.sub_add_cancel (by omega : L ≤ t)] using
      row_take (g := G) (t := t-L) d i.succ ((lift_le _ _).trans (by omega))
  simpa only [hf,lift,ite_true,Bool.false_eq_true,ite_false,Nat.sub_zero] using! hw

theorem marker (ht : 2*S ≤ t) (hb : t ≤ T) (he : t ≡ 0 [MOD H]) :
    y t = D - β - (1+2*D)*mean nn v t + (w:ℝ)/4 * O (t-L) (C).output +
      (B).residual β v y t := by
  have hu : L ≤ t := by unfold span at *;omega
  obtain ⟨ha,hr⟩ := h.routed (z := 0) ht hb (by rw [slot_zero];exact he)
  have hp := row_base (g := G) 0 (t-L)
  rw [slot_zero,add_zero,Nat.sub_add_cancel hu] at hp
  have hh := U.valid.marker_eq h.win.valid h.win.safe ha hr β
  dsimp only at hh
  rw [hp] at hh
  exact hh

end Course

end Relay
end Calendar
end Competing
