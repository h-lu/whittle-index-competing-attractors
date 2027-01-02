module
public import Solutions.Opening.Aim

/-! The only nonzero lag to the sampled marker has to come from a strictly inactive firing interval. -/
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

variable {d l r : ℕ}
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
namespace Frame
variable (f : U.Frame w δ β κ v z a b j)
include f

theorem source (ht : readyAt nn j a ≤ t) (hb : t ≤ b) (hf : focused nn v t)
    (he : off U w δ z t) (k : Step nn) (i : Fin nn)
    (hy : 81/10 ≤ z (back t k)) (hn : (B₁).W.slope i k ≠ 0) :
    (B₁).raw i (z (back t k)) ≤ -1/4 := by
  obtain ⟨l,hl⟩ := (f.slots ht hb hf).2 k hy
  obtain ⟨rfl,d,hk,hs⟩ := deliver f.win.valid.wire hn hl
  have hm : (B₁).W i (0,d) =
      if U.circuit.group i = Gate.fire ∧ d = false then 1/4 else 0 :=
    U.circuit.marker i d
  have hh : U.circuit.group i = Gate.fire ∧ d = false :=
    by_contra fun hv => hn (hs.trans (hm.trans (ite_eq_right hv)))
  have hL : L ≤ S := by unfold span;omega
  have hw := period_lt i.succ
  have hl : L ≤ t := by unfold readyAt at ht;omega
  have hx : back t k = t-L+slot i.succ := by
    rw [hk,hh.2,back,Calendar.wire,edge_ticks]
    have hm := shift false i.succ (0 : Label nn)
    simp only [lift, Bool.false_eq_true,ite_false,slot_zero,add_zero] at hm
    change t - lag false i.succ (0 : Label nn) = _
    omega
  rw [hx];exact he i hh.1

end Frame

end Logic.Table
end Competing.Calendar
