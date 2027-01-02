module
public import Solutions.Opening.Frame

/-! No premature activation on an ascending side. The inductive hypothesis is used only if there really is a preceding aligned slot. -/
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


theorem cold_step (hs : readyAt nn j a ≤ s) (he : marked nn b v s)
    (ht : s+H ≤ b) (hr : marked nn b v (s-L) → U.Cold w δ z (s-L))
    (hv : ∀ u, s ≤ u+S → u < s+H → u ≡ s [MOD L] → v u ≤ 7/10) :
    U.Cold w δ z s := by
  intro i hi
  rcases lt_or_ge (z (s+slot i.succ)) (81/10) with hy|hy
  · exact f.small hy
  have hl := slot_lt i.succ
  have hu : s+slot i.succ ≤ b := by omega
  have hh := f.routed hs he hu
  have hp := (hr (f.previous hs he hu hy)).rest
  have hL : L ≤ S := by unfold span;omega
  unfold readyAt at hs
  apply f.win.quiet (by omega) hu hh.1 hh.2 hi
  · have hm := row_base (g := (B₁).gates z) i.succ (s-L)
    rw [Nat.sub_add_cancel (show L ≤ s by omega)] at hm
    rw [hm]; exact hp
  intro k hk
  have hb := back_bounds (s+slot i.succ) k (by omega)
  exact hv _ (by omega) (by omega) (from_slot (by omega) hk)

theorem cold (ha : readyAt nn j a + 2*S ≤ l)
    (hp : ∀ s, l ≤ s+2*S → s+H ≤ l → s ≡ d [MOD L] → U.Cold w δ z s)
    (hv : ∀ u, l ≤ u+2*S → u < t → u ≡ d [MOD L] → v u ≤ 7/10)
    (hb : t ≤ b) (hs : l ≤ s+2*S) (ht : s+H ≤ t)
    (hd : s ≡ d [MOD L]) (he : marked nn b v s) :
    U.Cold w δ z s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases le_or_gt (s+H) l with hl|hl
    · exact hp s hs hl hd
    have hh := length_pos nn
    have hm : L+H ≤ S := by unfold span period;omega
    have hs' : s-L ≡ s [MOD L] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show s-(s-L) = L by omega])
    apply f.cold_step (by omega) he (by omega)
    · exact ih _ (by omega) (by omega) (by omega) (hs'.trans hd)
    exact fun u hu hu' he => hv u (by omega) (by omega) (he.trans hd)

end Frame

end Logic.Table
end Competing.Calendar
