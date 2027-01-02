module
public import Solutions.Relay.Drain

/-! Once a marker crosses the lower threshold, the preceding sample block is subcritical and the marker disappears. Sustained fire must produce that crossing. -/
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

theorem bound_period (h : t ≤ u + 2000) : t*period n ≤ u*period n+span n := by
  rw [span,← add_mul];exact Nat.mul_le_mul_right _ h

theorem past (h : t ≤ u) (hh : u*period n ≤ T) : t*period n ≤ T :=
  (Nat.mul_le_mul_right _ h).trans hh

namespace Course
variable (h : Course U w δ β y T)
include h

theorem drop (ha : 4000 ≤ a) (hb : b*L ≤ T) (hab : a ≤ b) (hl : (ℳ) a ≤ 35/100) :
    ∀ k, a+1+wait δ ≤ k → k ≤ b → (ℳ) k = 0 := by
  have hx : hist (ℳ) (a+1) (· ≤ 4/10) := by
    intro t ht hu
    by_contra! hv
    have he := h.near (a*L) (t*L) (past hab hb) (past (by omega) hb)
      (by have := bound_period (n := nn) (by omega : a ≤ t+2000);omega)
      (by have := past (by omega : t ≤ a) (le_refl (a*L));omega)
      ((mod_period _ _).trans (mod_period ..).symm) (by linarith)
    dsimp only at hv hl
    linarith [(abs_le.mp he).1]
  intro k hk hu
  have hp := h.fading (by omega : 4000 ≤ a+1) hb hx
  exact le_antisymm (hp.hit (by linarith [h.positive]) (by norm_num) hk hu
    (by linarith [enough h.positive])) (activity_unit ..).1

theorem extinguish (ha : 4000 ≤ a) (hb : b*L ≤ T)
    (hf : ∀ k, a ≤ k → k ≤ b →
      (∀ l, a ≤ l → l ≤ k → 35/100 < (ℳ) l) → (A) (k-1) (C).output = 1)
    (hk : a+2*wait δ+1 ≤ k) (hu : k ≤ b) : (ℳ) k = 0 := by
  obtain ⟨l,hl,hl',hv⟩ : ∃ l, a ≤ l ∧ l ≤ a+wait δ ∧ (ℳ) l ≤ 35/100 := by
    by_contra! hn
    let t := a+wait δ
    have ht : t ≤ b := by unfold t;omega
    have hh := h.falling ha (past ht hb)
      (fun i hi hi' => hf i hi (hi'.trans ht) (fun l hl hl' => hn _ hl (hl'.trans hi')))
    exact (hn _ (by unfold t;omega) (le_refl t)).not_ge
      ((hh.hit (by linarith [h.positive])
        (by norm_num) le_rfl le_rfl (enough h.positive)).trans (by norm_num))
  exact h.drop (by omega) hb (by omega) hv k (by omega) hu

theorem climb (ha : 4000 ≤ a) (hb : b*L ≤ T)
    (hx : hist (ℳ) a (3/5 ≤ ·)) (hf : ∀ k, a ≤ k → k ≤ b → (A) (k-1) (C).output = 0)
    (hk : a ≤ k) (hu : k ≤ b) :
    3/5 ≤ (ℳ) k ∧ (a+wait δ ≤ k → (ℳ) k = 1) := by
  have hp := h.ascent ha hb hx hf
  have hd : 0 < D/10 := by linarith [h.positive]
  constructor
  · linarith [hp.keep hd (by norm_num) hk hu]
  intro hh
  have hl := hp.hit hd (by norm_num) hh hu (by linarith [enough h.positive])
  exact le_antisymm (activity_unit ..).2 (by linarith)

end Course

end Relay
end Calendar
end Competing
