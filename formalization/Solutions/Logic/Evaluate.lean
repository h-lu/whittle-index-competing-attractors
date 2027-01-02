module
public import Solutions.Logic.Signals
public import Solutions.Logic.Bounds

/-! Equivalence of the finite coefficient array and every displayed
preclip expression, and evaluation of the nominal locked state. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]
namespace Table
open Gate
variable (U : Table Y)


theorem sum_formula (z y : Row Y) (m b) :
    U.circuit.argument z y m b = eval z (U.main b) + eval y (opp b) -
      U.price b + (if ext b then 12 else 0 : ℝ)*g₂ m := by
  simp only [Circuit.argument,U.actual]
  rfl

set_option maxHeartbeats 800000 in
theorem equation (z y : Row Y) (m b) :
    U.circuit.argument z y m b = U.eqn z y m b := by
  rw [U.sum_formula]
  cases b
  case work i =>
    simp only [eqn,opp,eval.zero,price,ext,main,Rat.cast_one,add_zero,Bool.false_eq_true,
      ite_false,zero_mul,Program.step_eq]
  case latch b =>
    cases b <;> simp [main,opp,price,ext,pair,eqn,delta,sgn] <;> ring
  all_goals simp [main,opp,price,ext,guarded,pair,eqn,delta,sgn,guardAt]
  all_goals ring


def target (i : Gate Y) : ℝ := if i = input then 1/2 else if lit i then 1 else 0

theorem init (i : Gate Y) : (U.circuit.atZero lit i:ℝ) = target i := by
  rw [Circuit.atZero]
  change ((if i = input then 1/2 else if lit i then 1 else 0 : ℚ):ℝ) = _
  unfold target
  split_ifs
  all_goals norm_num

theorem score_eq {i : Gate Y} (hi : i ≠ input) :
    (U.circuit.score lit i:ℝ) = U.eqn target 0 1 i := by
  have h₁ : U.circuit.weighted 0 i true = 0 := by simp [Circuit.weighted]
  have h₂ : (∑ x, (U.circuit.intended x i:ℝ)*target x) =
      (∑ x, (U.circuit.coef x i false:ℝ)*target x) + 1/2 := by
    have h₃ (x : Gate Y) : (U.circuit.intended x i:ℝ)*target x =
        (U.circuit.coef x i false:ℝ)*target x + (if x = input then (1:ℝ)/2 else 0) := by
      have h₄ : U.circuit.inp = input := rfl
      rw [Circuit.intended,h₄,Rat.cast_add,add_mul]
      by_cases hx : x = input <;> simp [hi,hx,target]
    simp only [h₃,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have h₃ : g₂ 1 = 1 := read_one (by norm_num)
  rw [← U.equation,Circuit.argument,h₁,h₂,h₃,Circuit.score]
  have h₀ : i ≠ U.circuit.inp := hi
  simp only [ite_eq_right h₀,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_sum,Rat.cast_one,Rat.cast_ofNat,U.init,apply_ite Rat.cast,Rat.cast_zero]
  split_ifs <;> norm_num <;> ring

end Table
end Competing.Calendar.Logic
