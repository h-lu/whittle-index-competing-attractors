module
public import Solutions.Logic.Signed

/-! The three layers of comparison at a recurrent state. The
two clock copies can depend on the power and suppression values.
Neither can contribute a positive offset with zero signed inputs. -/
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


def delay (p b r : ℝ) := read (r + p - 1 - 20*b)

structure Rest (z : Row Y) (p b c : ℝ) : Prop where
  source : z power = p
  silence : z mute = b
  watch : z clock = c
  small : z weight = 0
  start : ∀ i, z (ready i) = active p
  signed : ∀ i a, z (first i a) = 0 ∧ z (toggle i a) = 0 ∧ z (finalPair i a) = 0
  pieces : ∀ i a, z (part i a) = 0
  absolute : ∀ i, z (mag i) = 0
  times : ∀ i, z (time i) = if i then delay p b (delay p b c) else delay p b c
  weights : ∀ i, z (weightCopy i) = 0
  carried : ∀ i, z (carry i) = 0
  offsets : ∀ a, z (offsetGate a) = 0

namespace Flow
variable (h : Flow U m f S z)
include h

theorem comparison {p b c} (hp : Power p) (hb : Bit b)
    (hz : ∀ x ∈ S, z x power = p) (ht : ∀ x ∈ S, z x mute = b)
    (hk : ∀ x ∈ S, z x clock = c)
    (ho : ∀ x ∈ S, ∀ i, z x (work (U.P.out i)) = 0) :
    ∀ x ∈ S, Rest (z x) p b c := by
  have hw := h.weight_zero hp hb hz ht
  have hs := h.signed hw ho
  have h₁ (i a) : ∀ x ∈ S, z x (part i a) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,delta,(hs i x hx true).2.2,(hs i x hx false).2.2]
    exact read_zero (by linarith [h.low_bias hx])
  have h₂ (i) : ∀ x ∈ S, z x (mag i) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,h₁ i true x hx,h₁ i false x hx]
    exact read_zero (by linarith [h.low_bias hx])
  have h₃ (i) : ∀ x ∈ S, z x (carry i) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,h₂ i x hx]
    exact read_zero (by linarith [h.low_bias hx])
  have h₄ : ∀ x ∈ S, z x (weightCopy false) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,ite_eq_right (by decide),hw x hx]
    exact read_zero (by linarith [h.low_bias hx])
  have h₅ : ∀ x ∈ S, z x (weightCopy true) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,ite_eq_left rfl,h₄ x hx]
    exact read_zero (by linarith [h.low_bias hx])
  have h₆ (a) : ∀ x ∈ S, z x (offsetGate a) = 0 := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,delta,h₂ true x hx,h₂ false x hx,h₅ x hx]
    exact read_zero (by linarith [h.low_bias hx,h.nonneg hx (time true)])
  have h₇ : ∀ x ∈ S, z x (time false) = delay p b c := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,ite_eq_right (by decide),hk x hx,hz x hx,ht x hx];rfl
  have h₈ : ∀ x ∈ S, z x (time true) = delay p b (delay p b c) := by
    refine h.force (by simp) fun x hx y => ?_
    rw [Table.eqn,guardAt,ite_eq_left rfl,h₇ x hx,hz x hx,ht x hx];rfl
  intro x hx
  refine ⟨hz x hx,ht x hx,hk x hx,hw x hx,fun i => h.ready_all hp hz i x hx,
    fun i => hs i x hx,fun i a => h₁ i a x hx,fun i => h₂ i x hx,
    ?_,?_,fun i => h₃ i x hx,fun a => h₆ a x hx⟩
  · rintro (_|_)
    · exact h₇ x hx
    · exact h₈ x hx
  rintro (_|_)
  · exact h₄ x hx
  · exact h₅ x hx

end Flow
end Competing.Calendar.Logic
