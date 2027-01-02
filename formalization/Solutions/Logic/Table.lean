module
public import Solutions.Component.Finite
public import Mathlib.Tactic.DeriveFintype

/-! The finite update table for control, clock, reader, signed
channels, three comparison layers and two latches. The program
supplies only rational register coefficients and output locations.
The signs use false for minus and true for plus. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

inductive Gate (Y : Type)
  | input | tape | outside | power | conflict | alarm | fire | mute
  | ready (i : Fin 20)
  | clock | weight
  | work (j : Y)
  | first (i b : Bool)
  | toggle (i b : Bool)
  | finalPair (i b : Bool)
  | part (i b : Bool)
  | mag (i : Bool)
  | time (i : Bool)
  | weightCopy (i : Bool)
  | carry (i : Bool)
  | offsetGate (b : Bool)
  | latch (b : Bool)
  deriving Fintype

structure Program (Y : Type) where
  out : Bool → Y
  term : Y → Y → ℚ
  read : Y → ℚ
  event : Y → ℚ
  power : Y → ℚ

structure Table (Y : Type) where
  P : Program Y
  R : ℚ
  S : ℚ

def sign (b : Bool) : ℚ := if b then 1 else -1
def wire (i : Gate Y) (k : ℚ) (j : Gate Y) : ℚ := if j = i then k else 0
def pair (x : Bool → Gate Y) (k : ℚ) := wire (x true) k - wire (x false) k

namespace Program
variable (P : Program Y)
def total (j : Y) := ∑ i, |P.term j i|
def damp (j : Y) := 5 + |P.power j| + |P.event j| + |P.read j| + P.total j
def block (i : Y) : Gate Y → ℚ :=
  wire .power (1+P.power i) + wire .tape (P.read i) + wire (.ready 0) (P.event i) +
  (∑ j, wire (.work j) (P.term i j)) - wire .mute (P.damp i)
end Program

namespace Table
open Gate
variable (U : Table Y)

def lit : Gate Y → Bool
  | outside | power | mute | ready _ | clock | latch true => true
  | _ => false

def ext : Gate Y → Bool
  | outside => true
  | _ => false

def price : Gate Y → ℚ
  | input => 0
  | outside => 9
  | conflict => 14
  | alarm => 8
  | fire => 6
  | mute => 5
  | ready _ => 2
  | clock => 4*U.R+10
  | latch _ => 10
  | _ => 1

def guarded (x : Gate Y → ℚ) := x + wire power 1 - wire mute 20
def earlier (i : Fin 20) : Gate Y := if i.val = 0 then power else ready ⟨i.val-1,by omega⟩

def main : Gate Y → Gate Y → ℚ
  | input => 0
  | outside => 0
  | tape => wire power (3/2) - wire input 1 - wire mute 20
  | power => wire power 8 + wire outside 2
  | conflict => wire power 8
  | alarm => wire alarm 16 + wire (latch false) 16 + wire conflict 16
  | fire => wire alarm 8
  | mute => wire (latch true) 8
  | ready i => wire (earlier i) 4
  | clock => wire clock U.R + wire power (4*U.R+10) + wire mute 2
  | weight => wire weight (1/2) + wire power 3 - wire (ready 3) 2 - wire mute 20
  | work i => U.P.block i
  | first i b => guarded (wire weight (1/4) + pair (first i) (sign b/2))
  | toggle i b => guarded (wire (work (U.P.out i)) (1/4) - wire weight (1/8) +
      pair (first i) (sign b/2))
  | finalPair i b => guarded (wire weight (1/4) + pair (finalPair i) (sign b/2) +
      pair (toggle i) (sign b/2))
  | part i b => guarded (pair (finalPair i) (sign b))
  | mag i => guarded (wire (part i true) 1 + wire (part i false) 1)
  | time b => guarded (wire (if b then time false else clock) 1)
  | weightCopy b => guarded (wire (if b then weightCopy false else weight) 1)
  | carry i => guarded (wire (mag i) 1)
  | offsetGate b => guarded (pair mag (sign b/2) - wire (time true) (1/2) + wire (weightCopy true) (1/2))
  | latch b => wire (latch b) U.S + pair carry (sign b) - wire (offsetGate b) 2 +
      wire (ready 19) 10 - wire mute (if b then 0 else 2*U.S)

def opp : Gate Y → Gate Y → ℚ
  | conflict => wire power 8
  | _ => 0

def coef (j i : Gate Y) (d : Bool) : ℚ :=
  if d then opp i j else U.main i j - if j = input ∧ i ≠ input then 1 else 0

def circuit : Circuit (Gate Y) := ⟨input,tape,fire,ext,U.price,U.coef⟩

end Table
end Competing.Calendar.Logic
