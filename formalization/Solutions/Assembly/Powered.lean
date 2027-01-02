module
public import Solutions.Assembly.Decay

/-! Time zero is the first *full* cycle after the partial
power period. The switch and tape then have one free reading. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}

structure Powered (S : Spec I) (z : S.Trace) (d t : ℕ → ℝ) (x : Analog) : Prop where
  run : S.Stream z 1 d t
  cold : ∀ i, z 0 i = 0
  first : U (d 0)
  powered : ∀ k, d (k+1) = 1
  loaded : ∀ k, t (k+1) = x.val

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem vector : S.valid z := by
  intro k i
  cases k
  · rw [H.cold];exact uz
  rw [H.run];exact read_le _

theorem eqn (k i) :
    z (k+1) i = read (eval (z k) (d k) (t k) (S.row i)) := by
  rw [H.run,gate_one]

theorem ready (k) : z (k+1) (sync .ready) = d k := by
  rw [H.eqn,row,syncRow,at_start]
  cases k
  · exact H.first.read
  rw [H.powered,uo.read]

theorem first_rise : z 1 (sync .rise) = d 0 := by
  rw [H.eqn,row,syncRow,at_sub,at_start,at_pin,H.cold,sub_zero,H.first.read]

theorem next_rise : z 2 (sync .rise) = 1-d 0 := by
  rw [H.eqn,row,syncRow,at_sub,at_start,at_pin,H.ready,H.powered]
  exact read_of_mem ⟨by linarith [H.first.2],by linarith [H.first.1]⟩

theorem no_rise (k) : z (k+3) (sync .rise) = 0 := by
  rw [H.eqn,row,syncRow,at_sub,at_start,at_pin,H.ready,H.powered,H.powered,sub_self,uz.read]

theorem once (k) : z (k+1) (sync .once) = z k (sync .rise) := by
  rw [H.eqn,row,syncRow,at_pin,(H.vector ..).read]

theorem twice (k) : z (k+1) (sync .twice) = z k (sync .once) := by
  rw [H.eqn,row,syncRow,at_pin,(H.vector ..).read]

theorem spread (k) : z (k+1) (sync .spread) =
    read (z k (sync .rise)+z k (sync .once)+z k (sync .twice)) := by
  rw [H.eqn,row,syncRow,at_add,at_add,at_pin,at_pin,at_pin]

theorem middle (k) : z (k+1) (sync .middle) = z k (sync .once) := by
  rw [H.eqn,row,syncRow,at_pin,(H.vector ..).read]

theorem pick (k) : z (k+1) (sync .pick) = z k (sync .middle) := by
  rw [H.eqn,row,syncRow,at_pin,(H.vector ..).read]

theorem pulse (k) : z (k+1) (sync .pulse) = z k (sync .spread) := by
  rw [H.eqn,row,syncRow,at_pin,(H.vector ..).read]

theorem mask (k) : z (k+1) (sync .mask) = read (z k (sync .spread)-t k) := by
  rw [H.eqn,row,syncRow,at_sub,at_pin,at_input]

end Powered
end Spec
end Competing.Calendar.Assembly
