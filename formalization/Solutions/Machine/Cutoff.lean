module
public import Solutions.Machine.Score

/-! Execute the counter for a computed number of ticks. Even when
the description is too long, there is a defined bounded computation
and no need to recognize readiness of a future description. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

theorem Fast.ticks (D : Device Y Z) (hy : Fast p x y) (ha : Fast p x a) (hs : Small p a) :
    Fast p x (fun i => D.out (D.atTime (y i) (a i))) := by
  apply Fast.map (f := D.out) (y := fun i => D.atTime (y i) (a i)) _ D.emit
  exact iterate (r := fun i => D.atTime (y i)) ha hs (hy.map D.initial)
    ((D.transition.fast _ _).congr fun _ => (iterate_succ_apply' ..).symm)

theorem Fast.fixed_power (ha : Fast p x a) (hs : Small p a) (k) :
    Fast p x (fun i => a i^k) :=
  ha.pow (nat k) hs (.const k) (hs.pow k)

theorem Fast.countOnes (he : Fast p x b) (ha : Fast p x a)
    (hs : Small p (fun i => allowance (a i))) :
    Fast p x (fun i => Machine.countOnes (b i) (a i)) := by
  have hm := hs.mono (b := fun i => a i+2) (fun _ => budget_le _)
  have hv := ha.inc.inc.pow ha.inc hm (hm.mono fun _ => Nat.le_succ _) hs
  exact Fast.ticks counter (he.pair ha) (hv.fixed_power hs exponent) (hs.pow exponent)

theorem Small.stage (h : Small p (fun i => allowance (a i))) : Small p a :=
  h.mono fun _ => (Nat.le_add_right ..).trans (budget_le _)

theorem Small.dyadic (h : Small p (fun i => allowance (a i))) :
    Small p (fun i => 2^a i) := h.mono fun _ => (work_two _).trans (work_le _)

theorem Fast.dyadic (ha : Fast p x a) (hs : Small p a) (h₂ : Small p (fun i => 2^a i)) :
    Fast p x (fun i => 2^a i) := (nat 2).pow ha (.const 2) hs h₂

end Competing.Calendar.Machine
