module
public import Solutions.Logic.Work
public import Solutions.Timed.Schedule

/-! A small language for sparse rational rows with two external
readings. Its interpretation is exactly the work-gate update. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly

structure Line (Y : Type) where
  term : Y → ℚ
  tape : ℚ
  event : ℚ

variable {Y : Type} [Fintype Y]

namespace Line

def pin (i : Y) : Line Y := ⟨fun j => if j = i then 1 else 0,0,0⟩
def input : Line Y := ⟨0,1,0⟩
def start : Line Y := ⟨0,0,1⟩

instance : Zero (Line Y) := ⟨⟨0,0,0⟩⟩
instance : Add (Line Y) := ⟨fun f g => ⟨f.term + g.term,f.tape+g.tape,f.event+g.event⟩⟩
instance : Sub (Line Y) := ⟨fun f g => ⟨f.term - g.term,f.tape-g.tape,f.event-g.event⟩⟩
instance : SMul ℚ (Line Y) := ⟨fun a f => ⟨fun j => a*f.term j,a*f.tape,a*f.event⟩⟩

def collect {I : Type} [Fintype I] (u : I → Y) : Line Y :=
  ⟨∑ i, (pin (u i)).term,0,0⟩

def eval (v : Y → ℝ) (d t : ℝ) (f : Line Y) :=
  (∑ j, (f.term j:ℝ)*v j) + f.tape*t + f.event*d

variable (v : Y → ℝ) (d t : ℝ) (f g : Line Y)

@[simp] theorem at_pin (i) : eval v d t (pin i) = v i := by
  rw [eval,sum_eq_single i]
  · simp [pin]
  · intro j _ h;simp [pin,h]
  simp

@[simp] theorem at_input : eval v d t input = t := by simp [eval,input]
@[simp] theorem at_start : eval v d t start = d := by simp [eval,start]
@[simp] theorem at_zero : eval v d t 0 = 0 := by
  change eval v d t ⟨0,0,0⟩ = 0
  simp [eval]
@[simp] theorem at_add : eval v d t (f+g) = eval v d t f + eval v d t g := by
  change eval v d t ⟨_,_,_⟩ = _
  simp [eval,add_mul,sum_add_distrib]
  ring
@[simp] theorem at_sub : eval v d t (f-g) = eval v d t f - eval v d t g := by
  change eval v d t ⟨_,_,_⟩ = _
  simp [eval,sub_mul,sum_sub_distrib]
  ring
@[simp] theorem at_smul (a : ℚ) : eval v d t (a • f) = a * eval v d t f := by
  change eval v d t ⟨_,_,_⟩ = _
  simp [eval,mul_assoc,← mul_sum]
  ring
@[simp] theorem at_collect {I : Type} [Fintype I] (u : I → Y) :
    eval v d t (collect u) = ∑ i, v (u i) := by
  simp only [eval,collect,Finset.sum_apply,Rat.cast_sum,sum_mul,Rat.cast_zero,zero_mul,add_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa [eval,pin] using at_pin v d t (u i)

def make (out : Bool → Y) (rows : Y → Line Y) : Logic.Program Y where
  out := out
  term j := (rows j).term
  read j := (rows j).tape
  event j := (rows j).event
  power _ := 0

theorem update (p : ℝ) (out : Bool → Y) (rows : Y → Line Y) (i) :
    (make out rows).step p d t 0 v i = eval v d t (rows i) + p - 1 := by
  simp [make,Logic.Program.step,Logic.Program.line,eval]

end Line
end Competing.Calendar.Assembly
