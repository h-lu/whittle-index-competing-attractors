module
public import Solutions.Opening.Slot

/-! Row boundaries and routed slots on a finite noisy trajectory. The nearby large marker can change during the observation interval. -/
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


def Cold (U : Table Y) (w δ : ℚ) (z : ℕ → ℝ) (s : ℕ) :=
  ∀ i, U.circuit.group i ≠ input →
    (U.circuit.layout.board w δ).raw i (z (s+slot i.succ)) ≤ -1/4

def Steady (U : Table Y) (w δ : ℚ) (z : ℕ → ℝ) (s : ℕ) :=
  (∀ i, highGuard (U.circuit.group i) →
    5/4 ≤ (U.circuit.layout.board w δ).raw i (z (s+slot i.succ))) ∧
  (∀ i, lowGuard (U.circuit.group i) →
    (U.circuit.layout.board w δ).raw i (z (s+slot i.succ)) ≤ -1/4)

theorem Cold.rest (hh : U.Cold w δ z s) : U.Rest (O s) :=
  fun i hi => Window.low_read (hh i hi)
theorem Steady.holds (hh : U.Steady w δ z s) : U.Holds (O s) :=
  ⟨fun i hi => Window.high_read (hh.1 i hi),fun i hi => Window.low_read (hh.2 i hi)⟩

def marked (n b : ℕ) (v : ℕ → ℝ) (s : ℕ) :=
  ∃ u, u ≤ b ∧ s ≤ u+span n ∧ u ≤ s+span n ∧ 2/100 ≤ v u ∧ s ≡ u [MOD half n]

def readyAt (n j a : ℕ) := a + after n (count n) j + 4*span n

structure Frame (U : Table Y) (w δ : ℚ) (β κ : ℝ) (v z : ℕ → ℝ) (a b j : ℕ) : Prop where
  win : U.Window w δ β v z (a + span U.circuit.n) b
  track : Track (U.circuit.layout.board w δ) v z a b 1 β κ
  stable : Stable (U.circuit.layout.board w δ) κ (precision U.circuit.n:ℝ) (count U.circuit.n)
  narrow : Narrow (U.circuit.layout.board w δ) κ j
  tiny : (w:ℝ) ≤ 1/10000
  height : ∀ i, 82/10 ≤ ((U.circuit.layout.board w δ).start i:ℝ)

namespace Frame
variable (f : U.Frame w δ β κ v z a b j)
include f

theorem small {i : Fin nn} (hy : z t < 81/10) :
    (B₁).raw i (z t) ≤ -1/4 := by
  rw [Board.raw,div_le_iff₀ f.win.valid.lam]
  change _ ≤ -1/4 * (w:ℝ)
  linarith [f.height i,f.tiny]

theorem routed (hs : readyAt nn j a ≤ s) (he : marked nn b v s)
    (ht : s+slot i.succ ≤ b) :
    Active i.succ v (s+slot i.succ) ∧ Slots i.succ z (s+slot i.succ) := by
  obtain ⟨u,hu,h₁,h₂,hv,hr⟩ := he
  have hh : slot i.succ < span nn := by have := slot_lt i.succ;unfold span period;omega
  unfold readyAt at hs
  exact f.track.routed_pair f.stable f.win.safe f.narrow (by omega) ht hu (by omega)
    (by omega) hv (hr.add_right _)

theorem previous (hs : readyAt nn j a ≤ s) (he : marked nn b v s)
    (ht : s+slot i.succ ≤ b) (hy : 81/10 ≤ z (s+slot i.succ)) :
    marked nn b v (s-period nn) := by
  obtain ⟨u,hu,h₁,h₂,hv,hr⟩ := he
  have hh := slot_lt i.succ
  have hl : period nn + half nn ≤ span nn := by unfold span period;omega
  unfold readyAt at hs
  obtain ⟨k,l,hk,hv'⟩ := f.track.high f.stable (by unfold after margin at hs;omega) ht hy
  have hm := back_bounds (s+slot i.succ) k (by omega)
  have hn : back (s+slot i.succ) k ≡ u [MOD half nn] := by
    by_contra h
    have hz := f.track.silence f.stable f.win.safe f.narrow (by omega)
      (by omega) hu (by omega) (by omega) hv h
    linarith
  have hs' : s-period nn ≡ s [MOD period nn] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show s-(s-period nn) = period nn by omega])
  exact ⟨_,by omega,by omega,by omega,by linarith,(shrink hs').trans (hr.trans hn.symm)⟩

end Frame

end Logic.Table
end Competing.Calendar
