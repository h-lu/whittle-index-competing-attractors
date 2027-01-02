module
public import Solutions.Machine.Stack

/-! Three nonblank symbol tracks. The head read is exact for
symbols 0 through 3. Every actual tape will satisfy this guard. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

open Tape (Bits)
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

@[instance_reducible] def Reg.via {X : Type} (f : X → Y) : Reg X where
  Port := Port Y
  code x := code (f x)
  unit _ _ := Reg.unit _ _

def marks (w : List ℕ) (k : ℕ) := w.map (· == k)
def tracks (w : List ℕ) := (marks w 1,marks w 2,marks w 3)
instance tape : Reg (List ℕ) := Reg.via tracks

def scanned (w : List ℕ) :=
  if (marks w 1).headD false then 1 else
  if (marks w 2).headD false then 2 else
  if (marks w 3).headD false then 3 else 0

theorem scan_read {w : List ℕ} (h : w.headD 0 < 4) : scanned w = w.headD 0 := by
  cases w with
  | nil => rfl
  | cons b w =>
    simp at h
    interval_cases b <;> rfl

namespace Simple
variable {w : X → List ℕ} {a : X → ℕ}

theorem same (ha : Simple a) (k : ℕ) : Simple (fun x => a x == k) := by
  induction k generalizing a with
  | zero => exact ha.zero
  | succ k ih =>
    convert ha.pos.both (ih ha.dec) using 1
    funext x
    cases a x <;> simp

theorem tracks (hw : Simple w) : Simple (fun x => Machine.tracks (w x)) := hw

theorem blank : Simple (fun _ : X => ([] : List ℕ)) := nil.pair (nil.pair nil)

theorem scan (hw : Simple w) : Simple (fun x => scanned (w x)) :=
  hw.tracks.left.top.branch (nat 1)
    (hw.tracks.right.left.top.branch (nat 2) (hw.tracks.right.right.top.branch (nat 3) (nat 0)))

theorem popSymbol (hw : Simple w) : Simple (fun x => (w x).tail) := by
  have h : Simple (fun x => Machine.tracks (w x).tail) := by
    convert hw.tracks.left.drop.pair (hw.tracks.right.left.drop.pair hw.tracks.right.right.drop) using 1
    funext x;cases w x <;> rfl
  exact h

theorem pushSymbol (ha : Simple a) (hw : Simple w) : Simple (fun x => a x :: w x) :=
  ((ha.same 1).push hw.tracks.left).pair (((ha.same 2).push hw.tracks.right.left).pair
    ((ha.same 3).push hw.tracks.right.right))

end Simple

def data (x : Tape.Config) := (x.state,x.left,x.right,x.output.reverse)
instance : Reg Tape.Config := Reg.via data

theorem Simple.cfg {f : X → Tape.Config} :
    Simple f ↔ Simple (fun x => data (f x)) := Iff.rfl

theorem Simple.fields : Simple data := Simple.cfg.mp Simple.id

end Competing.Calendar.Machine
