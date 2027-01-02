module
public import Solutions.Relay.Pass

/-! One period after the first crossing every winning copy is one. Positive suppression and negative firing have distinct subsequent transitions. -/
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

namespace step
variable (h : step U p q z η) (he : η ≤ 3/5) (hg : U.Gains) (hp : U.Legal p)
include h he hg hp

theorem commit (hl : 1/20 ≤ (M) p (latch d))
    (hm : d = true ∨ Group U p mute 0) : Group U readings (latch d) 1 := by
  apply h.force (by simp [internal])
  intro i hi
  have hx : 1/25 ≤ U.inputRow p i (latch d) := by
    linarith [(abs_le.mp (band hp (by simp : latch d ≠ (fire : Gate I)) i)).1]
  have ht : (512:ℝ)*(1/25) ≤ J*U.inputRow p i (latch d) :=
    mul_le_mul hg.lock hx (by norm_num) (by linarith [hg.lock])
  have hs := Logic.Table.fed_unit hp i
  have hc : -1 ≤ sgn d * delta (U.inputRow p i) carry := by
    cases d <;> norm_num [sgn,sign,delta] <;>
      linarith [(hs (carry true)).1,(hs (carry true)).2,(hs (carry false)).1,(hs (carry false)).2]
  have hh : (if d then 0 else 2*J*U.inputRow p i mute) = 0 := by
    rcases hm with rfl|hm
    · rfl
    simp [hm.zero]
  rw [Logic.Table.eqn,hh]
  linarith [(hs (offsetGate d)).2,(hs (ready 19)).1]

theorem muted (hm : Group U p mute 1) :
    Group U readings (latch false) 0 := by
  apply h.off (by simp [internal])
  intro i hi
  have hs := Logic.Table.fed_unit hp i
  rw [Logic.Table.eqn,hm.fed (by simp)]
  norm_num [sgn,sign,delta]
  linarith [mul_le_of_le_one_right (by linarith [hg.lock] : 0 ≤ J) (hs (latch false)).2,
    hg.lock,(hs (carry false)).2,(hs (carry true)).1,(hs (offsetGate false)).1,(hs (ready 19)).2]

end step

namespace Decision
variable (h : Decision U w δ β y T a b η m d)
include h

theorem ready : 6000 ≤ m := by have := h.early;have := h.lateChoice;omega

theorem next (hk : m ≤ k) (hu : k < m+6) : step U ((A) k) 0 ((Zₗ) (k+1)) η :=
  h.extend h.ready (h.ready.trans hk) hu (hu.trans_le h.room)

theorem commit : Group U ((A) (m+1)) (latch d) 1 :=
  (h.next le_rfl (by omega)).commit h.err h.gains (legal _) h.large.le
    (Or.inr (h.unmuted h.ready le_rfl).silent)

theorem alive (hk : m ≤ k) (hu : k ≤ m+6) :
    Group U ((A) k) power 1 ∧ Group U ((A) k) conflict 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨h.power_on (by have := h.lateChoice;omega) le_rfl,(h.unmuted h.ready le_rfl).clear⟩
  | succ k hk ih =>
    have ht := h.next hk hu
    exact ⟨ht.powered h.err (legal _) (by rw [(ih (by omega)).1.avg];norm_num),
      ht.single h.err (legal _) rfl⟩

end Decision

end Relay
end Calendar
end Competing
