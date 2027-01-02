module
public import Solutions.Relay.Choice
public import Solutions.Signal.Increment

/-! Common clipped centers control both signs. This compares all copies to one scalar even when the inputs use excluding averages. -/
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

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

def Twin (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (g : Bool → Gate I) (e : ℝ) :=
  ∃ x, ∀ d, Around U p (g d) x e

theorem Twin.bound (h : Twin U p g' e) (hg : ∀ d, g' d ≠ fire) (i : Fin nn) :
    |delta (U.inputRow p i) g'| ≤ 2*e := by
  obtain ⟨x,hx⟩ := h
  have ht := (hx true).send (hg _) i
  have hf := (hx false).send (hg _) i
  rw [delta,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem Twin.mean (h : Twin U p g' e) : |delta ((M) p) g'| ≤ 2*e := by
  obtain ⟨x,hx⟩ := h
  have ht := (hx true).mean
  have hf := (hx false).mean
  rw [delta,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem Twin.initial (h : U.Rest p) (hg : ∀ d, g' d ≠ input) (he : 0 ≤ e) :
    Twin U p g' e := ⟨0,fun d => (rest_group h (hg d)).around he⟩

theorem twin_clip (hx : ∀ d, Around U z (g' d) x e) : Twin U readings g' e :=
  ⟨Calendar.read x,fun d i hi => clip_error (hx d i hi)⟩

namespace step
variable (h : step U p q z η)
include h

theorem twin_first (d c : Bool) (hu : Twin U p (first d) e) :
    Around U z (first d c) (guardAt ((M) p) ((M) p weight/4)) (e+η) := by
  intro i hi
  have ht := h.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,guardAt,feq _ (by simp [hi]),feq _ (g := power) (by simp [hi]),
    feq _ (g := mute) (by simp [hi])] at ht
  have hw := sign_bound c (hu.bound (by simp) i)
  rw [guardAt,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem twin_toggle (d c : Bool) (hu : Twin U p (first d) e) :
    Around U z (toggle d c)
      (guardAt ((M) p) ((M) p (work (U.P.out d))/4-(M) p weight/8)) (e+η) := by
  intro i hi
  have ht := h.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,guardAt,feq _ (by simp [hi]),feq _ (by simp [hi]),
    feq _ (g := power) (by simp [hi]),feq _ (g := mute) (by simp [hi])] at ht
  have hw := sign_bound c (hu.bound (by simp) i)
  rw [guardAt,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem twin_final {u : ℝ} (d c : Bool) (hv : Twin U p (finalPair d) u) (hg : Twin U p (toggle d) e) :
    Around U z (finalPair d c) (guardAt ((M) p) ((M) p weight/4)) (u+e+η) := by
  intro i hi
  have ht := h.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,guardAt,feq _ (by simp [hi]),feq _ (g := power) (by simp [hi]),
    feq _ (g := mute) (by simp [hi])] at ht
  have hw := sign_bound c ((abs_add_le ..).trans
    (add_le_add (hv.bound (by simp) i) (hg.bound (by simp) i)))
  rw [guardAt,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

end step

end Relay
end Calendar
end Competing
