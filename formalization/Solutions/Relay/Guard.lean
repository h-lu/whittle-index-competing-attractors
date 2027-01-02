module
public import Solutions.Relay.Delay

/-! Positive lock with a rising opponent and a separate criterion for entering the lock. -/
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

open Logic.Table

theorem guard_power (hp : U.Holds p) : Group U p power 1 :=
  fun i hi => hp.1 i (Or.inl hi)
theorem guard_fire (hp : U.Holds p) : Group U p fire 0 :=
  fun i hi => hp.2 i (Or.inr (Or.inl hi))

theorem locked (ha : Group U p power 1) (hb : Group U p mute 1)
    (hc : Group U p (latch true) 1) (hd : Group U p alarm 0)
    (he : Group U p fire 0) (hf : Group U p conflict 0)
    (hg : Group U p (latch false) 0) : U.Holds p := by
  constructor
  · rintro i (hi|hi|hi)
    · exact ha i hi
    · exact hb i hi
    exact hc i hi
  rintro i (hi|hi|hi|hi)
  · exact hd i hi
  · exact he i hi
  · exact hf i hi
  exact hg i hi

namespace step
variable (h : step U p q z η) (he : η ≤ 3/5) (hp : U.Legal p) (hg : U.Gains)
include h he hp hg

theorem preserve (hh : U.Holds p) (hq : (M) q power ≤ 4/10) : U.Holds readings := by
  constructor
  · intro i hi
    have hh' := (lit_high hg hp hh q hi).1
    have hi' : internal ((C).group i) := by
      rcases hi with hi|hi|hi <;> simp [internal,hi]
    apply read_one
    linarith [(abs_le.mp (h i hi')).1]
  intro i hi
  by_cases hc : (C).group i = Gate.conflict
  · exact h.no_conflict he (by linarith [(Logic.Table.mean_unit hp power).2]) i hc
  have hh' := (lit_low hg hp hh (show U.Rest 0 from fun _ _ => rfl) hi).1
  have hi' : internal ((C).group i) := by
    rcases hi with hi|hi|hi|hi <;> simp [internal,hi]
  have heq : (C).net p q i = (C).net p 0 i := by
    rw [net_eq,net_eq]
    rcases hi with hi|hi|hi|hi
    all_goals first | exact (hc hi).elim | rw [hi,Logic.Table.eqn,Logic.Table.eqn]
  apply read_zero
  linarith [(abs_le.mp (h i hi')).2]

end step

end Relay
end Calendar
end Competing
