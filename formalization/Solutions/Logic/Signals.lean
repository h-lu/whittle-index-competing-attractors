module
public import Solutions.Logic.Table

/-! Sparse rational rows evaluated on real register values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

open Gate
abbrev Row (Y : Type) := Gate Y → ℝ

def eval (z : Row Y) (f : Gate Y → ℚ) := ∑ j, (f j:ℝ)*z j

namespace eval
variable (z : Row Y) (f g : Gate Y → ℚ)
@[simp] theorem zero : eval z 0 = 0 := by simp [eval]
@[simp] theorem add : eval z (f+g) = eval z f + eval z g := by
  simp [eval,add_mul,sum_add_distrib]
@[simp] theorem sub : eval z (f-g) = eval z f - eval z g := by
  simp [eval,sub_mul,sum_sub_distrib]
@[simp] theorem single (i k) : eval z (wire i k) = (k:ℝ)*z i := by
  rw [eval,sum_eq_single i]
  · simp [wire]
  · intro j _ h; simp [wire,h]
  simp
@[simp] theorem many (f : Y → Gate Y → ℚ) : eval z (∑ j, f j) = ∑ j, eval z (f j) := by
  simp only [eval,Finset.sum_apply,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
end eval

def sgn (b : Bool) := (sign b:ℝ)
def delta (z : Row Y) (c : Bool → Gate Y) := z (c true)-z (c false)
def guardAt (z : Row Y) (x : ℝ) := x + z power - 1 - 20*z mute

namespace Program
variable (P : Program Y)
def line (z : Y → ℝ) (p d t : ℝ) (i : Y) :=
  (∑ j, (P.term i j:ℝ) * z j) + P.power i * p + P.read i * t + P.event i * d
def step (p d t b : ℝ) (z : Y → ℝ) (i : Y) :=
  P.line z p d t i + p - 1 - P.damp i * b

theorem step_eq (z : Row Y) (i) :
    eval z (P.block i) - 1 =
      P.step (z Gate.power) (z (ready 0)) (z tape) (z mute) (z ∘ work) i := by
  simp only [block,step,line,eval.sub,eval.add,eval.many,eval.single,Rat.cast_add,
    Rat.cast_one,comp_apply]
  ring
end Program

namespace Table
variable (U : Table Y)

def eqn (z y : Row Y) (m : ℝ) : Gate Y → ℝ
  | input => 0
  | tape => z power/2 - z input + z power - 1 - 20*z mute
  | outside => 12*g₂ m - 9
  | power => 8*z power + 2*z outside - 1
  | conflict => 8*z power + 8*y power - 14
  | alarm => 16*z alarm + 16*z (latch false) + 16*z conflict - 8
  | fire => 8*z alarm - 6
  | mute => 8*z (latch true) - 5
  | ready i => 4*z (earlier i) - 2
  | clock => U.R*z clock + (4*(U.R:ℝ)+10)*(z power - 1) + 2*z mute
  | weight => z weight/2 + 3*z power - 2*z (ready 3) - 1 - 20*z mute
  | work i => U.P.step (z Gate.power) (z (ready 0)) (z tape) (z mute) (z ∘ work) i
  | first i b => guardAt z (z weight/4 + sgn b * delta z (first i)/2)
  | toggle i b => guardAt z (z (work (U.P.out i))/4 - z weight/8 + sgn b * delta z (first i)/2)
  | finalPair i b => guardAt z (z weight/4 + sgn b * (delta z (finalPair i)+delta z (toggle i))/2)
  | part i b => guardAt z (sgn b * delta z (finalPair i))
  | mag i => guardAt z (z (part i true)+z (part i false))
  | time b => guardAt z (z (if b then time false else clock))
  | weightCopy b => guardAt z (z (if b then weightCopy false else weight))
  | carry i => guardAt z (z (mag i))
  | offsetGate b => guardAt z ((sgn b*delta z mag - z (time true) + z (weightCopy true))/2)
  | latch b => U.S*z (latch b) + (sgn b*delta z carry - 2*z (offsetGate b)) +
      10*(z (ready 19)-1) - (if b then 0 else 2*(U.S:ℝ)*z mute)

end Table
end Competing.Calendar.Logic
