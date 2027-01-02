module
public import Solutions.Escape.Station

/-! The instability test for the two possible uncommitted
configurations. It applies to the actual hardware feedback. -/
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
  {R : Scene U.circuit.layout w δ ε θ v q}

namespace Station
variable (h : Station R x t)
include h

theorem pos_eq : U.eqn (R.act x t) 0 1 (latch true) = U.S*R.act x t (latch true) := by
  rw [eqn,delta,h.rest.carried,h.rest.carried,h.rest.offsets,h.rest.start,active_one]
  simp

theorem committed : R.act x t (latch true) = 1 := by
  have hk := h.gains.lock
  have hz : R.act x t (latch true) ≠ 0 := by
    intro hz
    refine h.test (by simp) (by simp) (by simp) U.latch_fan ?_ ?_ ?_
    · simp [circuit,coef,main,pair,wire];linarith
    · rw [h.pos_eq,hz];norm_num
    rw [eqn,hz];norm_num
  have he := h.fixed (latch true) (by simp)
  rw [h.pos_eq] at he
  have hh := read_of_fixed (a := U.S) (b := 0) (v := R.act x t (latch true))
    (by linarith) (by rw [add_zero];exact he.symm)
  simpa [hz] using hh

theorem muted : R.act x t mute = 1 := by
  rw [h.fixed mute (by simp),eqn,h.committed]
  exact read_one (by norm_num)

theorem negative : R.act x t (latch false) = 0 := by
  have hu := mul_le_mul_of_nonneg_left (R.act_unit x t (latch false)).2
    (show 0 ≤ (U.S:ℝ) by linarith [h.gains.lock])
  rw [h.fixed (latch false) (by simp),eqn,delta,h.rest.carried,h.rest.carried,
    h.rest.offsets,h.rest.start,active_one,h.muted]
  apply read_zero
  simp
  linarith [h.gains.lock]

theorem alarm_eq : U.eqn (R.act x t) 0 1 alarm = 16*R.act x t alarm - 8 := by
  rw [eqn,h.negative,no_conflict R h.live x h.sink.1]
  ring

theorem calm : R.act x t alarm = 0 := by
  have he := h.fixed alarm (by simp)
  rw [h.alarm_eq] at he
  have hh := read_of_fixed (a := 16) (b := -8) (v := R.act x t alarm)
    (by norm_num) he.symm
  rcases hh with ht|ht|ht
  · exact ht
  · exfalso
    refine h.test (by simp) (by simp) (by simp) U.alarm_fan ?_ ?_ ?_
    · norm_num [circuit,coef,main,wire]
    · rw [h.alarm_eq,ht];norm_num
    rw [eqn,ht];norm_num
  have hy : R.act x t alarm < 6/10 := (flow R h.live).limit x h.sink.1
  linarith

end Station
end Table
end Competing.Calendar.Logic
