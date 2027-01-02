module
public import Solutions.Calibration.Direct

/-! The effect on the covariance one date after a surviving age.
At the last age the two successor laws are identical. -/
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

def joint (A : Hardware m p) (a b : Bool) (t : ℕ) :=
  A.reset (fun y => F.row A.ρ a t y * F.row A.ρ b t y) - F.reset A a t * F.reset A b t

def part (A : Hardware m p) (a b : Bool) (r j : ℕ) (w : Word p) :=
  (1-A.ρ)*(F.tail A.ρ a r j w * F.tail A.ρ b r j w)
    - F.reset A a (r+(j+1))*F.tail A.ρ b r j w
    - F.reset A b (r+(j+1))*F.tail A.ρ a r j w

theorem next (A : Hardware m p) (r a b u w) (j : Fin p) :
    F.cov A a b (r+(j.val+2)) (slot u w j.castSucc) false =
      F.joint A a b (r+(j.val+2)) + A.ρ * F.part A a b r (j.val+1) w := by
  have ht (v) : F.row A.ρ v (r+(j.val+2)) (slot u w j.succ) =
      F.tail A.ρ v r (j.val+1) w := F.at_word _ _ _ _ _ _
  simp only [cov,Hardware.step_apply,Hardware.advance,atom_apply,ht,joint,part,reset]
  ring

theorem memory_eq (h : A.Legal) (i a b r) (k : Age p) :
    F.post A i a b r k =
      A.ρ^(k.val+2) * change A i (F.part A a b r (k.val+1)) := by
  rw [post,Hardware.effect_apply,Hardware.word,Hardware.word,push_apply,push_apply]
  cases k using Fin.lastCases with
  | last =>
    have hv (d : Bool) :
        A.birth i d (fun w => F.cov A a b (r+(p+2)) (slot (A.family i d) w (Fin.last p)) false) =
        F.cov A a b (r+(p+2)) (pool false) false := by
      simp only [cov,Hardware.step_apply,Hardware.final]
      rw [prob_const (h.prob ..)]
      simp [Hardware.go]
    have hz : F.part A a b r (p+1) = fun _ => 0 := by ext;simp [part,F.tail_last]
    simp only [Fin.val_last,comp_def,hv,hz,constant h]
    ring
  | cast j =>
    simp only [Fin.val_castSucc,comp_def,F.next,eval_add,prob_const (h.prob i _),eval_mul,
      change,LinearMap.sub_apply,pow_succ A.ρ (j.val+1)]
    ring

theorem part_eq (A : Hardware m p) (i a b r j) :
    change A i (F.part A a b r j) =
      (1-A.ρ)*F.moment A i a b r j -
      F.reset A a (r+(j+1))*F.meanAt A i b r j -
      F.reset A b (r+(j+1))*F.meanAt A i a r j := by
  change change A i ((1-A.ρ) • (fun w => F.tail A.ρ a r j w * F.tail A.ρ b r j w) -
      F.reset A a (r+(j+1)) • F.tail A.ρ b r j -
      F.reset A b (r+(j+1)) • F.tail A.ρ a r j) = _
  rw [map_sub,map_sub,map_smul,map_smul,map_smul]
  rfl

end Screen
end Competing.Memory.Calibration
