module
public import Solutions.Relay.Group

/-! Power, conflict, alarm and fire transitions. Their margins allow the larger paired-marker disturbance. -/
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

local notation "M" => Circuit.avg C
local notation "readings" => Calendar.read ∘ z
variable {x : ℝ}

namespace step
variable (h : step U p q z η) (he : η ≤ 3/5) (hp : U.Legal p)
include h he

include hp in
theorem light (ha : Group U p outside 1) : 4/10 ≤ (M) readings power := by
  apply mean_lower
  intro i hi
  apply (read_of_mem (by norm_num : (4:ℝ)/10 ∈ Set.Icc 0 1)).symm.trans_le
  apply read_mono
  have hh := h.eqn hi (by simp [internal])
  rw [Logic.Table.eqn,ha.fed (by simp)] at hh
  linarith [(Logic.Table.fed_unit hp i power).1,(abs_le.mp hh).1]

include hp in
theorem powered (ha : 4/10 ≤ (M) p power) : Group U readings power 1 := by
  apply h.force (by simp [internal])
  intro i _
  rw [Logic.Table.eqn]
  linarith [(abs_le.mp (band hp (by simp : power ≠ (fire : Gate I)) i)).1,
    (Logic.Table.fed_unit hp i outside).1]

theorem conflict (ha : Group U p power 1) (hb : Group U q power 1) :
    Group U readings Gate.conflict 1 := by
  apply h.force (by simp [internal])
  intro i _
  rw [Logic.Table.eqn,ha.fed (by simp),hb.fed (by simp)]
  linarith

include hp in
theorem ring (ha : Group U p alarm 1 ∨ Group U p (latch false) 1 ∨ Group U p Gate.conflict 1) :
    Group U readings alarm 1 := by
  apply h.force (by simp [internal])
  intro i _
  rw [Logic.Table.eqn]
  have h₁ := (Logic.Table.fed_unit hp i alarm).1
  have h₂ := (Logic.Table.fed_unit hp i (latch false)).1
  have h₃ := (Logic.Table.fed_unit hp i Gate.conflict).1
  rcases ha with ha|ha|ha <;> rw [ha.fed (by simp)] <;> linarith

theorem firing (ha : Group U p alarm 1) : Group U readings fire 1 := by
  apply h.force (by simp [internal])
  intro i _
  rw [Logic.Table.eqn,ha.fed (by simp)]
  linarith

include hp in
theorem single : q = 0 → Group U readings Gate.conflict 0 := by
  intro hh;subst q
  have hq : Group U 0 power 0 := fun _ _ => rfl
  apply h.off (by simp [internal])
  intro i _
  rw [Logic.Table.eqn,hq.zero]
  linarith [(Logic.Table.fed_unit hp i power).2]

theorem disarmed (ha : Group U p alarm 0) (hb : Group U p Gate.conflict 0)
    (hc : (M) p (latch false) ≤ 1/10) : Group U readings alarm 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,ha.zero,hb.zero,feq p (by simp [hi])]
  linarith

theorem quiet (ha : Group U p alarm 0) : Group U readings fire 0 := by
  apply h.off (by simp [internal])
  intro i _
  rw [Logic.Table.eqn,ha.zero]
  linarith

theorem openGate (ha : (M) p (latch true) ≤ 1/10) : Group U readings mute 0 := by
  apply h.off (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,feq p (by simp [hi])]
  linarith

theorem suppress (ha : Group U p (latch true) 1) : Group U readings mute 1 := by
  apply h.force (by simp [internal])
  intro i _
  rw [Logic.Table.eqn,ha.fed (by simp)]
  linarith
end step

end Relay
end Calendar
end Competing
