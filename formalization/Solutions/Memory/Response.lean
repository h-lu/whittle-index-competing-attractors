module
public import Solutions.Memory.Step

/-! The signed finite response is the difference of word cohorts of
each surviving age. Its resolvent equation holds for every continuation
rule, since its support consists entirely of memory positions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory.Hardware
open Node Mass
variable {m p : ℕ} (A : Hardware m p)

def effect (i : Ctrl m) (k : Age p) : Mass (Node m p) :=
  (A.ρ^(k.val+1)) • (A.word i true k - A.word i false k)

def response : Node m p → Mass (Node m p)
  | ctrl i => ∑ k, A.effect i k
  | _ => 0

def evolve (rule : Node m p → Bool) (f : Node m p → ℚ) (x : Node m p) := A.step (rule x) x f

theorem effect_apply (i k f) :
    A.effect i k f = A.ρ^(k.val+1) * (A.word i true k f - A.word i false k f) := rfl

theorem response_apply (i f) :
    A.response (ctrl i) f = ∑ k, A.effect i k f := by simp [response,LinearMap.sum_apply]

theorem step_diff (i f) : A.step true (ctrl i) f - A.step false (ctrl i) f = A.effect i 0 f := by
  rw [step_apply,step_apply,go,go,effect_apply,Fin.val_zero,pow_one]
  ring

theorem go_next (rule : Node m p → Bool) (f : Node m p → ℚ)
    (a : Bool) (u : Word p) (k : Fin p) :
    A.evolve rule f (slot a u k.castSucc) = A.reset f + A.ρ * f (slot a u k.succ) := by
  rw [evolve,step_apply,advance,atom_apply]

theorem go_final (rule : Node m p → Bool) (f : Node m p → ℚ) (a : Bool) (u : Word p) :
    A.evolve rule f (slot a u (Fin.last p)) = A.reset f + A.ρ * coin m p f := by
  rw [evolve,step_apply,final]

namespace Legal
variable {A} (h : A.Legal)
include h

theorem next (rule : Node m p → Bool) (f : Node m p → ℚ) (i a) (k : Fin p) :
    A.word i a k.castSucc (A.evolve rule f) = A.reset f + A.ρ * A.word i a k.succ f := by
  have hu : (A.evolve rule f) ∘ (fun w => slot (A.family i a) w k.castSucc) =
      (fun _ => A.reset f) + A.ρ • (fun w => f (slot (A.family i a) w k.succ)) :=
    funext fun w => A.go_next rule f _ w _
  rw [word,push_apply,hu,map_add,map_smul,prob_const (h.prob i a)]
  rfl

theorem last (rule : Node m p → Bool) (f : Node m p → ℚ) (i a) :
    A.word i a (Fin.last p) (A.evolve rule f) = A.reset f + A.ρ * coin m p f := by
  rw [word,push_apply,show A.evolve rule f ∘ (fun w => slot (A.family i a) w (Fin.last p)) =
    fun _ => A.reset f + A.ρ * coin m p f from funext fun w => A.go_final rule f _ w,
    prob_const (h.prob i a)]

theorem push_effect (rule f i) (k : Fin p) :
    A.effect i k.castSucc (A.evolve rule f) = A.effect i k.succ f := by
  rw [effect_apply,effect_apply,h.next,h.next,Fin.val_succ,Fin.val_castSucc,pow_succ _ (k.val+1)]
  ring

theorem end_effect (rule f i) : A.effect i (Fin.last p) (A.evolve rule f) = 0 := by
  rw [effect_apply,h.last,h.last,sub_self,mul_zero]

theorem zero (x) : A.response x (fun _ => 1) = 0 := by
  cases x with
  | ctrl i =>
    rw [response_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [effect_apply,(h.word_prob ..).2,(h.word_prob ..).2,sub_self,mul_zero]
  | _ => rfl

theorem telescope (rule f x) :
    A.step true x f - A.step false x f = A.response x f - A.response x (A.evolve rule f) := by
  cases x with
  | ctrl i =>
    rw [A.step_diff,response_apply,response_apply,Fin.sum_univ_succ,
      Fin.sum_univ_castSucc (fun k => A.effect i k (A.evolve rule f)),h.end_effect]
    simp_rw [h.push_effect]
    ring
  | _ => simp [step,go,response]

theorem inactive {i} (hi : A.responsive i = false) : A.response (ctrl i) = 0 := by
  apply LinearMap.ext
  intro f
  rw [response_apply,LinearMap.zero_apply]
  exact sum_eq_zero fun k _ => by rw [effect_apply,h.same hi,sub_self,mul_zero]

end Legal
end Competing.Memory.Hardware
