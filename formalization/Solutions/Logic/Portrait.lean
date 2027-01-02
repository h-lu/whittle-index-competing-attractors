module
public import Solutions.Logic.Work

/-! Finite parametrization of every gate reading on a live side.
Only two real inputs are retained, the marker and the budget reading. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

open Gate
variable {d : ℕ} {f : V d → V d} {S : Set (V d)} {U : Table Y} {m : ℝ} {z : V d → Row Y}
  {x u : V d}


abbrev Flags := Option Bool × Bool × Bool × (Bool → Option Bool) × Option Bool

namespace Table
variable (U : Table Y)
def reader (p b r : ℝ) := read (p/2 - r + p - 1 - 20*b)

def snapshot (m r p b c : ℝ) (l : Bool → ℝ) (a : ℝ) : Row Y
  | input => r
  | outside => boost m
  | power => p
  | mute => b
  | clock => c
  | tape => reader p b r
  | work j => U.P.normal p b (reader p b r) j
  | ready _ => active p
  | latch i => l i
  | alarm => a
  | time i => if i then delay p b (delay p b c) else delay p b c
  | _ => 0

def portrait (m r : ℝ) (k : Flags) : Row Y :=
  let p := triple (1/7) k.1
  let b := digit k.2.1
  let c := digit k.2.2.1
  let l := fun i => latVal U p b i (k.2.2.2.1 i)
  U.snapshot m r p b c l (alarmVal (l false) k.2.2.2.2)
end Table

namespace Flow
variable (h : Flow U m f S z)
include h

theorem portrait {r} (hg : U.Gains) (hd : U.P.Decays) (hm : m ≤ 1/2 ∨ m = 1)
    (hi : ∀ x ∈ S, z x input = r) (hn : ∀ x ∈ S, z x conflict = 0) :
    ∃ k, ∀ x ∈ S, z x = U.portrait m r k := by
  obtain ⟨p,hp,_,hz⟩ := h.level hm
  obtain ⟨b,hb,ht,_⟩ := h.mute_value hg
  obtain ⟨c,hc,_,hk⟩ := h.clock_value hg hp hb hz ht
  have hh : ∀ x ∈ S, z x tape = Table.reader p b r := h.tape_state hz ht hi
  obtain ⟨he,ho⟩ := h.settled hd hp hb hz ht hh
  have hw := h.comparison hp hb hz ht hk ho
  choose j hj using h.latches hg hw
  obtain ⟨a,ha⟩ := h.alarm_state (hj false) hn
  obtain ⟨p',hp'⟩ := triple_mem hp
  obtain ⟨b',hb'⟩ := hb.choose
  obtain ⟨c',hc'⟩ := hc.choose
  refine ⟨⟨p',b',c',j,a⟩,fun x hx => ?_⟩
  simp only [Table.portrait,hp',hb',hc']
  have hr := hw x hx
  funext i
  cases i with
  | input => exact hi x hx
  | tape => exact hh x hx
  | outside => exact h.external x hx
  | power => exact hz x hx
  | conflict => exact hn x hx
  | alarm => exact ha x hx
  | fire => exact h.fired x hx
  | mute => exact ht x hx
  | clock => exact hk x hx
  | weight => exact hr.small
  | work i => exact congrFun (he x hx) i
  | ready i => exact hr.start i
  | first i a => exact (hr.signed i a).1
  | toggle i a => exact (hr.signed i a).2.1
  | finalPair i a => exact (hr.signed i a).2.2
  | part i a => exact hr.pieces i a
  | mag i => exact hr.absolute i
  | time i => exact hr.times i
  | weightCopy i => exact hr.weights i
  | carry i => exact hr.carried i
  | offsetGate i => exact hr.offsets i
  | latch i => exact hj i x hx

end Flow
end Competing.Calendar.Logic
