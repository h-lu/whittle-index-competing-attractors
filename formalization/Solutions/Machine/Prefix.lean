module
public import Solutions.Machine.Natural

/-! Computing the digit sum, leading run and body of a frame.
The numeric bound is exponential only in the bit length. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
open Competing.Tape (Bits)
variable {w : I → Bits}


theorem value_bound (w : Bits) : Tape.numeral w < 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [Tape.numeral_push,List.length_append,List.length_singleton,pow_succ]
    have := b.toNat_le
    omega

theorem prior_bound (hw : Small p (fun i => 2^(w i).length)) :
    Small (p.during fun i => (w i).length) (fun u => Tape.numeral ((w u.arg).take u.k)) :=
  hw.outer.mono (fun u => (value_bound _).le.trans (Nat.pow_le_pow_right (by decide)
    (by rw [List.length_take];exact min_le_right ..)))

namespace Fast

theorem take (hw : Fast p x w) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => (w i).take (a i)) := by
  have hh := (hw.takePair ha hs).left
  simpa using hh.reverse (hs.mono fun i => by simp)

theorem get (hw : Fast p x w) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => (w i).getD (a i) false) :=
  (hw.takePair ha hs).right.top.congr (fun i => by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD])

theorem numeral (hw : Fast p x w) (hs : Small p (fun i => (w i).length))
    (hh : Small p (fun i => 2^(w i).length)) :
    Fast p x (fun i => Tape.numeral (w i)) := by
  let r := fun i k => Tape.numeral ((w i).take k)
  refine (repeatSteps r hw.len hs (nat 0) ?_).congr (fun i => by simp [r])
  have ht : Fast (p.during fun i => (w i).length) (entry x r)
      (fun u => (w u.arg).getD u.k false) := hw.outer.get index hs.index
  refine ((previous.double (prior_bound hh)).add ht.toNat
    ((Small.const 1).mono (fun _ => Bool.toNat_le _))).congr (fun u => ?_)
  dsimp only [r]
  rw [List.take_succ_eq_append_getElem u.bound,Tape.numeral_push,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u.bound];rfl

theorem ones_rev (hw : Fast p x w) (hs : Small p (fun i => (w i).length)) :
    Fast p x (fun i => ((w i).reverse.takeWhile _root_.id).length) := by
  let r := fun i k => (((w i).take k).reverse.takeWhile _root_.id).length
  refine (repeatSteps r hw.len hs (nat 0) ?_).congr (fun i => by simp [r])
  have ht : Fast (p.during fun i => (w i).length) (entry x r)
      (fun u => (w u.arg).getD u.k false) := hw.outer.get index hs.index
  refine (ht.branch previous.inc (nat 0)).congr (fun u => ?_)
  dsimp only [r]
  rw [List.take_succ_eq_append_getElem u.bound,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem u.bound,List.reverse_append]
  cases (w u.arg)[u.k]'u.bound <;> simp

theorem ones (hw : Fast p x w) (hs : Small p (fun i => (w i).length)) :
    Fast p x (fun i => ((w i).takeWhile _root_.id).length) := by
  simpa using (hw.reverse hs).ones_rev (by simpa using hs)

end Fast
end Competing.Calendar.Machine
