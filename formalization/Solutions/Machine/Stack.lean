module
public import Solutions.Machine.Primitive

/-! Separated radix-four bit tracks with blank tails. The length
is maintained independently, including for all-zero words. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

open Tape (Bits)
def stack : Bits → ℝ
  | [] => 0
  | b :: w => (3*bit b+stack w)/4

theorem stack_unit (w) : stack w ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => simp [stack]
  | cons b w ih =>
    cases b <;> simp only [stack,bit,Bool.false_eq_true,ite_true,ite_false] <;>
      constructor <;> linarith [ih.1,ih.2]

theorem top (w : Bits) : read (2*stack w + -1/2) = bit (w.headD false) := by
  cases w with
  | nil => norm_num [stack,read,bit,Memory.clip]
  | cons b w =>
    cases b
    · simp [stack,bit];exact read_zero (by linarith [(stack_unit w).2])
    simp [stack,bit];exact read_one (by linarith [(stack_unit w).1])

theorem popped (w : Bits) :
    read (4*stack w + -3*bit (w.headD false) + 0) = stack w.tail := by
  cases w with
  | nil => norm_num [stack,read,bit,Memory.clip]
  | cons b w =>
    rw [List.headD_cons,List.tail_cons,stack]
    convert read_of_mem (stack_unit w) using 2
    ring

theorem pushed (w : Bits) (b : Bool) :
    read (3/4*bit b + 1/4*stack w + 0) = stack (b::w) := by
  convert read_of_mem (stack_unit (b::w)) using 2
  rw [stack];ring

instance bits : Reg Bits where
  Port := Bool
  code w i := if i then stack w else unary w.length
  unit w i := by
    split
    · exact stack_unit _
    exact unary_bound _

variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

namespace Simple
variable {w : X → Bits} {b : X → Bool}

theorem nil : Simple (fun _ : X => ([] : Bits)) := by
  intro i
  change Bool at i
  exact ⟨.const 0,fun _ => by cases i <;> exact read_zero (by simp)⟩

theorem track (hw : Simple w) : Componentwise (fun x => stack (w x)) := hw true
theorem len (hw : Simple w) : Simple (fun x => (w x).length) := fun _ => hw false

theorem top (hw : Simple w) : Simple (fun x => (w x).headD false) := by
  intro i
  refine (hw.track.lin 2 (-1/2)).congr fun x => ?_
  push_cast
  exact Machine.top _

theorem drop (hw : Simple w) : Simple (fun x => (w x).tail) := by
  intro i
  change Bool at i
  cases i
  · exact (hw.len.dec.count).congr (fun x => by
      change _ = unary (w x).tail.length
      rw [List.length_tail])
  refine (Componentwise.mix 4 (-3) 0 hw.track hw.top.bitwise).congr fun x => ?_
  push_cast
  exact popped _

theorem push (hb : Simple b) (hw : Simple w) : Simple (fun x => b x :: w x) := by
  intro i
  change Bool at i
  cases i
  · exact hw.len.inc.count
  refine (Componentwise.mix (3/4) (1/4) 0 hb.bitwise hw.track).congr fun x => ?_
  push_cast
  exact pushed _ _

end Simple
end Competing.Calendar.Machine
