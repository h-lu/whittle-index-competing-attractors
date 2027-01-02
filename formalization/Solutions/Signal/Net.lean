module
public import Solutions.Signal.Exclusion

/-! Recover the logical net plus the exact self-exclusion term at a particular physical copy. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Calendar.Logic Calendar.Logic.Gate
variable {I : Type} [Fintype I] {U : Logic.Table I} {j j' : Fin U.circuit.n}
  {g : Gate I} {a d : Bool}
local notation "C" => U.circuit
local notation "M" => U.circuit.n
local notation "F" => Fin U.circuit.n → ℝ

theorem net (x y : F) (m : ℝ) (hj : (C).group j = g) :
    (C).net x y j + (if Logic.Table.ext g then 12 else 0 : ℝ)*g₂ m =
    U.eqn ((C).avg x) ((C).avg y) m g +
      ((C).intended g g:ℝ)*((C).feed x g j-(C).avg x g) := by
  have hz : (C).coef g g true = 0 := (Logic.Table.local_only g).2.2
  have hr : (∑ z, ((C).intended z g:ℝ)*(C).feed x z j) =
      (∑ z, ((C).intended z g:ℝ)*(C).avg x z) +
        ((C).intended g g:ℝ)*((C).feed x g j-(C).avg x g) := by
    rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single g]
    · ring
    · intro z _ hn;rw [Circuit.feed_ne _ _ (hj.trans_ne hn.symm),sub_self]
    simp
  rw [← U.equation,Circuit.net,Circuit.receivers,hj,hz,Rat.cast_zero,zero_mul,hr,
    Circuit.argument]
  change _ = (_ + (if Logic.Table.ext g then 12 else 0 : ℝ)*g₂ m) + _
  ring

theorem first_net (x y : F) (hj : (C).group j = first a d) :
    (C).net x y j =
      guardAt ((C).avg x) ((C).avg x weight/4 + sgn d * delta ((C).avg x) (first a)/2) +
      ((C).intended (first a d) (first a d):ℝ) *
        ((C).feed x (first a d) j-(C).avg x (first a d)) := by
  simpa only [Logic.Table.eqn,Logic.Table.ext,Bool.false_eq_true,ite_false,zero_mul,add_zero]
    using net x y 0 hj

def u (U : Logic.Table I) (a : Bool) (x : Fin U.circuit.n → ℝ) :=
  delta (U.circuit.avg x) (first a)

theorem update {x v e : F} (z : ℝ)
    (hh : ∀ d j, (C).group j = first a d →
      ∃ y : F, v j = (C).net x y j + z + e j) :
    u U a v = u U a x + (∑ j, (U.coeff a j:ℝ)*e j) := by
  have he (d : Bool) : (C).avg v (first a d) =
      guardAt ((C).avg x) ((C).avg x weight/4 + sgn d * delta ((C).avg x) (first a)/2) +
        z + (C).avg e (first a d) := by
    apply average (g := first a d) (show first a d ≠ (C).fire by simp [Logic.Table.circuit]) x e
      (r := ((C).intended (first a d) (first a d):ℝ))
    intro j hj
    obtain ⟨y,hy⟩ := hh d j hj
    rw [hy,first_net x y hj];ring
  rw [u,delta,he,he,signed_avg]
  norm_num [sgn,sign,u,delta,guardAt]
  ring

end Signal
end Competing
