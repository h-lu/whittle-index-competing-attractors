module
public import Solutions.Opening.Steady

/-! When only a pair can issue control inputs, every nonzero feedback lag must be the unique ordinary feedback wire. The output is strictly below its responsive interval. -/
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


def focused (n : ℕ) (v : ℕ → ℝ) (t : ℕ) :=
  ∀ u, t ≤ u+2*span n → u < t → 0 < v u → u ≡ t [MOD half n]

theorem slots (ht : readyAt nn j a ≤ t) (hb : t ≤ b) (hf : focused nn v t) :
    Active (0 : Label nn) v t ∧ Slots (0 : Label nn) z t := by
  have ha : a+settle nn (count nn)+4*S ≤ t := by unfold readyAt after margin at ht;omega
  constructor
  · intro k hk
    have hu := back_bounds t k (by omega)
    have hp := (f.track.levels _ (by omega : a ≤ back t k) (by omega)).1.lt_of_ne hk.symm
    have he := hf _ (by omega) (by omega) hp
    rw [slot_zero]
    exact he.add_left_cancel (by rw [add_zero];exact (reached (k := k) (by omega : S ≤ t)).reduce.symm)
  intro k hk
  have hu := back_bounds t k (by omega)
  obtain ⟨m,i,hm,hv⟩ := f.track.high f.stable (by omega) (by omega) hk
  have hh := back_bounds (back t k) m (by omega)
  have he := hf _ (by omega) (by omega) (by linarith : 0 < v (back (back t k) m))
  have hr := reached (k := m) (by omega : S ≤ back t k)
  rw [hm] at hr
  refine ⟨i,he.add_left_cancel ?_⟩
  rw [slot_zero,add_zero]
  exact (shrink (anchored (by omega) hr)).symm

theorem back_marked (ht : readyAt nn j a ≤ t) (hb : t ≤ b) (hf : focused nn v t)
    (hy : 81/10 ≤ z (t-L+slot i.succ)) : marked nn b v (t-L) := by
  have ha : a+settle nn (count nn)+4*S ≤ t := by unfold readyAt after margin at ht;omega
  have hm : L ≤ S := by unfold span;omega
  have hq := period_lt i.succ
  obtain ⟨k,l,_,hv⟩ := f.track.high f.stable (by omega) (by omega) hy
  have hh := back_bounds (t-L+slot i.succ) k (by omega)
  have he := hf _ (by omega) (by omega) (by linarith : 0 < v (back (t-L+slot i.succ) k))
  have hs : t-L ≡ t [MOD L] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show t-(t-L) = L by omega])
  exact ⟨_,by omega,by omega,by omega,by linarith,(shrink hs).trans he.symm⟩

def off (U : Table Y) (w δ : ℚ) (z : ℕ → ℝ) (t : ℕ) :=
  ∀ i, U.circuit.group i = fire → (U.circuit.layout.board w δ).raw i
    (z (t-period U.circuit.n+slot i.succ)) ≤ -1/4

theorem no_fire (ht : readyAt nn j a ≤ t) (hb : t ≤ b) (hf : focused nn v t)
    (hc : marked nn b v (t-L) → U.Cold w δ z (t-L) ∨ U.Steady w δ z (t-L)) :
    off U w δ z t := by
  intro i hi
  rcases lt_or_ge (z (t-L+slot i.succ)) (81/10) with hy|hy
  · exact f.small hy
  rcases hc (f.back_marked ht hb hf hy) with h|h
  · exact h i (by simp [hi])
  exact h.2 i (by simp [lowGuard,hi])

theorem marker (ht : readyAt nn j a ≤ t) (hb : t ≤ b) (hf : focused nn v t)
    (he : off U w δ z t) :
    z t = (B₁).marker β v t + (B₁).residual β v z t := by
  have hr := f.slots ht hb hf
  have hx := U.valid.marker_eq f.win.valid f.win.safe hr.1 hr.2 β
  have hh : L ≤ S := by unfold span;omega
  have hl : L ≤ t := by unfold readyAt at ht;omega
  have hp := row_base (g := (B₁).gates z) 0 (t-L)
  rw [slot_zero,add_zero,Nat.sub_add_cancel hl] at hp
  have hz : O (t-L) U.circuit.output = 0 :=
    Window.low_read (he _ (U.circuit.output_group))
  dsimp only at hx
  rwa [hp,hz,mul_zero,add_zero] at hx

end Frame

end Logic.Table
end Competing.Calendar
