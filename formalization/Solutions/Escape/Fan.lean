module
public import Solutions.Escape.Growth

/-! The only external receiver of the positive latch is mute.
The only external receiver of the alarm is fire. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

namespace Table
open Gate
variable {U : Table Y} {w δ ε : ℚ} {q : ℝ} {t s : ℕ}
  {θ : Trim U.circuit.n} {v : Values U.circuit.n} {x u : Space U.circuit.n}
  (R : Scene U.circuit.layout w δ ε θ v q)


theorem latch_fan (U : Table Y) (i : Gate Y) (hi : i ≠ latch true) (hn : i ≠ mute) :
    U.circuit.coef (latch true) i false = 0 := by
  cases i
  case latch b => cases b <;> simp_all [circuit,coef,main,pair,wire]
  case ready j => simp [circuit,coef,main,wire,earlier];split <;> simp
  case time b => cases b <;> simp [circuit,coef,main,guarded,wire]
  case weightCopy b => cases b <;> simp [circuit,coef,main,guarded,wire]
  all_goals simp [circuit,coef,main,guarded,pair,wire,Program.block] at *

theorem alarm_fan (U : Table Y) (i : Gate Y) (hi : i ≠ alarm) (hn : i ≠ fire) :
    U.circuit.coef alarm i false = 0 := by
  cases i
  case ready j => simp [circuit,coef,main,wire,earlier];split <;> simp
  case time b => cases b <;> simp [circuit,coef,main,guarded,wire]
  case weightCopy b => cases b <;> simp [circuit,coef,main,guarded,wire]
  all_goals simp [circuit,coef,main,guarded,pair,wire,Program.block] at *

end Table
end Competing.Calendar.Logic
