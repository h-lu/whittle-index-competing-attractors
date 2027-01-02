module
public import Solutions.Find.Weights

/-! Realization of the variable reset and tilt parameters by the
finite controller laws and both full transition arrays. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Memory
open Birth Mass
variable {J I : Type} {p m : ℕ} {a : X → ℚ} {ε : X → ℚ} {S : Table m p}
  {θ : X → Ctrl m → Tilt p}

open Node

structure Readable (u : X → U) (A : X → Hardware m p) : Prop where
  scale : PR u (fun x => (A x).ε)
  step : ∀ a y, PM u (fun x => (A x).step a y)
  effect : ∀ i k, PM u (fun x => (A x).effect i k)

def Reads (u : X → U) (θ : X → Ctrl m → Tilt p) :=
  ∀ i k l, PR u (fun x => θ x i k l)

namespace Reads

variable (h : Reads u θ) (he : PR u ε) (S : Table m p)
include he

omit h in
theorem survive : PR u (fun x => 1-64*ε x) := (PR.const 1).minus ((PR.const 64).mul he)

omit h in
theorem move (i k) : PR u (fun x => (S.make (ε x) (θ x)).move i k) :=
  (PR.const (S.line i k)).div ((survive he).pow (k.val+1))

omit h in
theorem threshold (j k) : PR u (fun x => (S.make (ε x) (θ x)).thresholds j k) := by
  unfold Plan.thresholds Plan.base
  refine PR.add (PR.add (PR.const _) ?_) ?_
  · split
    · exact PR.const _
    change PR u (fun x => S.excess (ε x) k)
    unfold Table.excess;split
    · exact (PR.const _).div ((PR.const _).mul ((survive he).pow _))
    exact PR.const _
  split
  · exact PR.const _
  exact move he S _ _

include h

theorem draw (i w) : PM u (fun x => (S.make (ε x) (θ x)).Dword i w) := by
  have hd := move (θ := θ) he S i
  by_cases hi : S.input i
  · simp only [Plan.Dword,Table.make,hi,ite_true]
    exact individual hd (h i) w
  simp only [Plan.Dword,Table.make,ite_eq_right hi]
  exact bulk hd w

theorem joint (i) : PM u (fun x => (S.make (ε x) (θ x)).pair i) := by
  by_cases hi : ref i
  · simp only [Plan.pair,hi,ite_true,coupled]
    exact (PM.const _).bind fun w => (h.draw he S i w).push _
  simp only [Plan.pair,ite_eq_right hi]
  exact Birth.threshold (threshold he S) _ _

theorem word (i a k) :
    PM u (fun x => (S.make (ε x) (θ x)).device.word i a k) := by
  let f : Word p → Node m p := fun w => slot (if decide (∃ k, S.line i k ≠ 0) then a else true) w k
  change PM u (fun x => push (outcome ((S.make (ε x) (θ x)).pair i) (ref i) a) f)
  by_cases hi : a = ref i
  · simp only [outcome,hi,ite_true]
    exact ((h.joint he S i).push Prod.fst).push _
  simp only [outcome,ite_eq_right hi]
  exact ((h.joint he S i).push Prod.snd).push _

theorem go (a y) : PM u (fun x => (S.make (ε x) (θ x)).device.go a y) := by
  cases y
  · exact h.word he S _ _ _
  all_goals simp only [Hardware.go,Plan.device];exact PM.const _

theorem device : Readable u (fun x => (S.make (ε x) (θ x)).device) := by
  refine ⟨he,fun a y j => ?_,fun i k j => ?_⟩
  · simp only [coeff,Hardware.step_apply,Hardware.reset_apply]
    have eq (x) : (S.make (ε x) (θ x)).device.width = S.width := rfl
    simp only [eq]
    exact (he.mul (PR.const _)).add ((survive he).mul (h.go he S a y j))
  simp only [coeff,Hardware.effect_apply]
  exact ((survive he).pow _).mul ((h.word he S i true k j).minus (h.word he S i false k j))

end Reads
end Memory
end Competing
