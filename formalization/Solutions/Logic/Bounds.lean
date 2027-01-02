module
public import Solutions.Logic.Table

/-! Structural checks on the actual sparse table, including the
second use of the input group at the tape reader. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]
namespace Table
open Gate
variable (U : Table Y)


theorem disabled (i : Gate Y) : U.main i fire = 0 := by
  cases i <;> simp [main,guarded,earlier,pair,Program.block,Finset.sum_apply,wire]
  all_goals split_ifs <;> simp

theorem use (i : Gate Y) : U.main i input = if i = tape then -1 else 0 := by
  cases i <;> simp [main,guarded,earlier,pair,Program.block,Finset.sum_apply,wire]
  all_goals split_ifs <;> simp

omit [Fintype Y] in
theorem local_only (i : Gate Y) : opp i input = 0 ∧ opp i fire = 0 ∧ opp i i = 0 := by
  cases i <;> simp [opp,wire]

theorem actual (i j : Gate Y) : U.circuit.intended j i = U.main i j := by
  change (if false then opp i j else U.main i j - if j = input ∧ i ≠ input then 1 else 0) +
    (if j = input ∧ i ≠ input then 1 else 0) = _
  simp

theorem comp (i : Gate Y) (hi : i ≠ input) :
    U.circuit.coef input i false = if i = tape then -2 else -1 := by
  change U.coef input i false = _
  simp only [coef, Bool.false_eq_true,ite_false,U.use,hi,ne_eq,not_false_eq_true,and_self,ite_true]
  split <;> norm_num

theorem valid : U.circuit.Valid := by
  constructor
  · exact show (input : Gate Y) ≠ fire by simp
  · exact show (tape : Gate Y) ≠ input by simp
  · intro i b
    change U.coef fire i b = _
    cases b <;> simp [coef,U.disabled, (local_only i).2.1]
  · intro i b
    change U.coef i input b = _
    cases b <;> simp [coef,opp,main]
  · intro i b
    change |U.coef input i b| ≤ _
    cases b
    · by_cases h : i = input
      · simp [h,coef,main]
      change |U.circuit.coef input i false| ≤ _
      rw [U.comp i h];split <;> norm_num
    simp [coef,(local_only i).1]
  intro i j
  change 0 ≤ opp j i
  cases j <;> simp [opp,wire]
  split <;> norm_num

theorem local_control : U.circuit.NoCrossSelf := fun b => (local_only b).2.2
theorem pure : U.circuit.ext U.circuit.inp = false := rfl

theorem alarm_gate : U.circuit.Alarm alarm := by
  refine ⟨U.valid,by change (alarm : Gate Y) ≠ input;simp,by change (alarm : Gate Y) ≠ fire;simp,?_,?_⟩
  · rintro i (rfl|hi)
    · rw [U.actual]
      change U.price alarm + 2 ≤ _
      norm_num [price,main,wire]
    change i = fire at hi
    rw [hi,U.actual]
    change U.price fire + 2 ≤ _
    norm_num [price,main,wire]
  rintro i (rfl|hi) j
  · rw [U.actual]
    simp only [main,wire,Pi.add_apply]
    split_ifs <;> norm_num
  change i = fire at hi
  rw [hi,U.actual]
  simp only [main,wire]
  split <;> norm_num

theorem response : U.circuit.Response alarm := by
  refine ⟨U.alarm_gate,?_,rfl,rfl,?_,?_,fun _ => rfl,rfl⟩
  · rw [U.actual];norm_num [main,wire]
  · rw [U.actual];norm_num [circuit,main,wire]
  intro b hb
  rw [U.actual];simp [circuit,main,wire,hb]

end Table
end Competing.Calendar.Logic
