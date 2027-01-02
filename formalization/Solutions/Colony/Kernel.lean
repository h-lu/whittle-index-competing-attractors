module
public import Solutions.Colony.Source

/-! Exact realization of the positive single-arm kernel under either action. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

open Mass
variable {P : Plan m p} (h : P.Admissible)

theorem without (a : Bool) (z : Node m p) (f : Node m p → ℚ) :
    (source h).E (fun e => (f (fresh P e a z):ℝ)) =
      (P.device.go a z f : ℝ) := by
  rw [draw]
  cases z with
  | ctrl i =>
    simp only [fresh,issue,Chance.const]
    rw [Chance.marginal (joint h) i
      (fun z => (f (slot (P.device.family i a) (choose (ref i) a (sanitize (P.move i) z)) 0):ℝ))]
    exact birth_test h i a (fun w => f (slot (P.device.family i a) w 0))
  | spare =>
    simp only [fresh,Chance.const]
    exact Chance.cast_E (flat_prob (Word p)) (fun w => f (slot true w 0))
  | pool u =>
    simp only [fresh,Chance.const,fair,Hardware.go,coin_apply]
    push_cast;rfl
  | slot r w k =>
    simp only [fresh,Hardware.go]
    split
    · simp
    simp only [Chance.const,fair,coin_apply]
    push_cast;rfl

theorem transition_test (a : Bool) (z : Node m p) (f : Node m p → ℚ) :
    (source h).E (fun e => (f (tick P e a z):ℝ)) = (P.device.step a z f : ℝ) := by
  rw [draw,reset_test,Hardware.step_apply,Rat.cast_add,Rat.cast_mul,← without h,draw]
  have hr (d : Option (Node m p)) (u : Ctrl m → Birth.Pair p) (w : Word p) (x : Bool) :
      fresh P (⟨d,u,w⟩,x) a z = fresh P (⟨none,u,w⟩,x) a z := by cases z <;> rfl
  have h₀ (u : Ctrl m → Birth.Pair p) (w : Word p) (x : Bool) :
      tick P (⟨none,u,w⟩,x) a z = fresh P (⟨none,u,w⟩,x) a z := rfl
  have h₁ (j) (u : Ctrl m → Birth.Pair p) (w : Word p) (x : Bool) :
      tick P (⟨some j,u,w⟩,x) a z = j := rfl
  simp only [h₀,h₁,hr,Chance.const,← Rat.cast_mul,← Rat.cast_sum,basis]
  rw [add_comm];rfl

def kernel (a : Bool) (z : Node m p) := Chance.rational (h.legal.step_prob a z)

theorem transition (a : Bool) (z : Node m p) :
    (source h).map (fun e => tick P e a z) = kernel h a z := by
  apply Chance.ext_pm
  intro y
  rw [kernel,Chance.pm_rational,coeff,← transition_test h a z (flag y),Chance.pm,Chance.E_map]
  apply Chance.congr
  intro e
  simp [flag,eq_comm,apply_ite Rat.cast]

theorem row (v : QVec (size m p)) (a : Bool) (z y : Node m p) :
    (kernel h a z).pm y = (P.device.arm v).real.P a (num z) (num y) := by
  rw [kernel,Chance.pm_rational,← Hardware.transition _ v];rfl

end Colony
end Competing
