module
public import Solutions.Calibration.Screen

/-! Differentiating the two direct allocation weights of a controller.
The action at r contributes innovation covariance at r+1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}

theorem first_eval (A : Hardware m p) (i a r d) :
    A.step d (ctrl i) (F.row A.ρ a (r+1)) =
      F.reset A a (r+1) + A.ρ*A.birth i d (F.tail A.ρ a r 0) := by
  rw [Hardware.step_apply,Hardware.go,Hardware.word,push_apply]
  congr 2
  exact congrArg _ (funext fun w => F.at_word A.ρ a r 0 (A.family i d) w)

theorem second_eval (A : Hardware m p) (i a b r d) :
    A.step d (ctrl i) (fun y => F.row A.ρ a (r+1) y * F.row A.ρ b (r+1) y) =
      A.reset (fun y => F.row A.ρ a (r+1) y * F.row A.ρ b (r+1) y) +
      A.ρ*A.birth i d (fun w => F.tail A.ρ a r 0 w * F.tail A.ρ b r 0 w) := by
  rw [Hardware.step_apply,Hardware.go,Hardware.word,push_apply]
  congr 2
  apply congrArg
  ext w
  exact congrArg₂ (·*·) (F.at_word A.ρ a r 0 _ w) (F.at_word A.ρ b r 0 _ w)

theorem first_same (h : F.meanAt A i a r 0 = 0) :
    A.step false (ctrl i) (F.row A.ρ a (r+1)) = A.step true (ctrl i) (F.row A.ρ a (r+1)) := by
  rw [meanAt,change,LinearMap.sub_apply,sub_eq_zero] at h
  rw [F.first_eval,F.first_eval,h]

def direct (A : Hardware m p) (i) (a b : Bool) (r : ℕ) :=
  F.cov A a b (r+1) (ctrl i) false - F.cov A a b (r+1) (ctrl i) true

theorem direct_eq (ha : F.meanAt A i a r 0 = 0) (hb : F.meanAt A i b r 0 = 0) :
    F.direct A i a b r = A.ρ * F.moment A i a b r 0 := by
  simp only [direct,cov,F.first_same ha,F.first_same hb,F.second_eval,moment,change,
    LinearMap.sub_apply]
  ring

def post (A : Hardware m p) (i) (a b : Bool) (r : ℕ) (k : Age p) :=
  - A.effect i k (fun x => F.cov A a b (r+(k.val+2)) x false)

def gradient (A : Hardware m p) (i) (a b : Bool) (r : ℕ) :=
  F.direct A i a b r + ∑ k, F.post A i a b r k

theorem gradient_symm (A : Hardware m p) (i a b r) :
    F.gradient A i a b r = F.gradient A i b a r := by
  simp only [gradient,direct,post,F.cov_symm A a b]

end Screen
end Competing.Memory.Calibration
