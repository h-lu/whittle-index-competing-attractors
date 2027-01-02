module
public import Solutions.Relay.Seed

/-! Persistence after an alarm. The previous output feeds a marker one period later. -/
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

namespace Course
variable (h : Course U w δ β y T)
include h

theorem warm (ha : 3/5 ≤ (ℳ) a) (hk : a ≤ k) (hu : k ≤ a+2000)
    (hb : k*L ≤ T) : 3/10 ≤ (ℳ) k := by
  have hh := h.near (k*L) (a*L) hb (past hk hb)
    (by have := bound_period (n := nn) hu;omega)
    (by have := Nat.mul_le_mul_right (period nn) hk;omega)
    ((mod_period ..).trans (mod_period ..).symm) ((by norm_num : (1:ℝ)/10 ≤ 3/5).trans ha)
  dsimp only at ha ⊢;linarith [(abs_le.mp hh).1]

theorem sounding (hk : a ≤ k) (ha : 4000 ≤ a)
    (hb : k*L+H ≤ T) (hx : Group U ((A) a) alarm 1)
    (hy : Group U ((A) a) fire 1)
    (hv : ∀ j, a < j → j ≤ k → 35/100 < (ℳ) j) :
    Group U ((A) k) alarm 1 ∧ Group U ((A) k) fire 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hx,hy⟩
  | succ j hj ih =>
    have hp := ih (prior_bound (by omega) hb) (fun _ hl hu => hv _ hl (by omega))
    have ht := h.trans (by omega : 4000 ≤ j) hb
      ((by norm_num : (3:ℝ)/10 ≤ 35/100).trans (hv _ (by omega) le_rfl).le)
    exact ⟨ht.ring le_rfl (legal _) (Or.inl hp.1),ht.firing le_rfl hp.1⟩

theorem clear (ha : 4000 ≤ a) (hb : b*L+H ≤ T) (hx : Group U ((A) a) alarm 1)
    (hy : Group U ((A) a) fire 1) (hk : a+2*wait δ+2 ≤ k) (hu : k ≤ b) :
    (ℳ) k = 0 := by
  refine h.extinguish (b := b) (a := a+1) (by omega) (by omega) ?_ (by omega) hu
  intro j hj hj' hv
  exact (h.sounding (by omega : a ≤ j-1) ha (prior_bound (by omega) hb)
    hx hy (fun _ hl hu => hv _ hl (by omega))).2.out

theorem sound (ha : 4000 ≤ a) (hb : (a+1)*L+H ≤ T)
    (hx : Group U ((A) a) alarm 1) (hv : 3/10 ≤ (ℳ) (a+1)) :
    Group U ((A) (a+1)) alarm 1 ∧ Group U ((A) (a+1)) fire 1 := by
  have ht := h.trans ha hb hv
  exact ⟨ht.ring le_rfl (legal _) (Or.inl hx),ht.firing le_rfl hx⟩

end Course

end Relay
end Calendar
end Competing
