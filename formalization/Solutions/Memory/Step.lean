module
public import Solutions.Memory.Reset

/-! Conditional on no reset, a controller starts a word, an intermediate
position advances one age, and the end of any word draws a fair pool state. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node Mass
variable {m p : ℕ}

def coin (m p : ℕ) : Mass (Node m p) :=
  (1/2:ℚ) • (atom (pool true) + atom (pool false))

theorem coin_apply (f : Node m p → ℚ) :
    coin m p f = (f (pool true) + f (pool false))/2 := by
  simp [coin,smul_eq_mul];ring

theorem coin_prob (m p : ℕ) : prob (coin m p) :=
  ⟨fun f hf => (div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num : (0:ℚ) ≤ 2)).trans_eq
    (coin_apply f).symm, by rw [coin_apply];norm_num⟩

theorem atom_prob {X : Type} (x : X) : prob (atom x) := ⟨fun _ h => h x,rfl⟩

def normal : Node m p → Bool
  | ctrl i => ref i
  | _ => false

namespace Hardware
variable (A : Hardware m p)

def word (i : Ctrl m) (a : Bool) (k : Age p) : Mass (Node m p) :=
  push (A.birth i a) (fun w => slot (A.family i a) w k)

def go (a : Bool) : Node m p → Mass (Node m p)
  | ctrl i => A.word i a 0
  | slot u w k => if h : k.val < p
      then atom (slot u w ⟨k.val+1,by omega⟩) else coin m p
  | pool _ => coin m p
  | spare => push A.fair (fun w => slot true w 0)

def step (a : Bool) (x : Node m p) : Mass (Node m p) := A.reset + A.ρ • A.go a x

theorem step_apply (a : Bool) (x : Node m p) (f) :
    A.step a x f = A.reset f + A.ρ * A.go a x f := rfl

theorem advance (a u : Bool) (w : Word p) (k : Fin p) :
    A.go a (slot u w k.castSucc) = atom (slot u w k.succ) := by
  rw [go,dite_eq_left (show k.castSucc.val < p from k.isLt)];rfl

theorem final (a u : Bool) (w : Word p) :
    A.go a (slot u w (Fin.last p)) = coin m p := by simp [go]

theorem step_ctrl (a : Bool) (x : Node m p) (i) :
    coeff (A.step a x) (ctrl i) = A.ε * A.width i := by
  have h : ∀ (u : Mass (Word p)) a k, push u (fun w => (slot a w k : Node m p)) (flag (ctrl i)) = 0 := by
    intro u a k
    simp [Function.comp_def,flag,show (fun _ : Word p => (0:ℚ)) = 0 from rfl]
  have hz : coin m p (flag (ctrl i)) = 0 := by simp [coin_apply,flag]
  rw [coeff,step_apply,show A.reset (flag (ctrl i)) = _ from A.reset_ctrl i]
  cases x with
  | slot u w k =>
    rw [go]
    split
    · simp [flag]
    rw [hz];ring
  | ctrl j => rw [go,word,h];ring
  | spare => rw [go,h];ring
  | pool _ => rw [go,hz];ring

namespace Legal
variable {A} (h : A.Legal)
include h

theorem word_prob (i a k) : Mass.prob (A.word i a k) := push_prob (h.prob i a) _

theorem go_prob (a : Bool) (x) : Mass.prob (A.go a x) := by
  cases x with
  | ctrl i => exact h.word_prob i a _
  | slot u w k => rw [go];split;exact atom_prob _;exact coin_prob m p
  | pool _ => exact coin_prob m p
  | spare => exact push_prob h.extra _

theorem step_total (a x) : A.step a x (fun _ => 1) = 1 := by
  rw [step_apply,h.reset_total,(h.go_prob a x).2,ρ];ring

theorem step_pos (a x y) : 0 < coeff (A.step a x) y :=
  add_pos_of_pos_of_nonneg (h.reset_pos y)
    (mul_nonneg h.survive.le (plus_coeff (h.go_prob a x).1 y))

theorem step_prob (a x) : Mass.prob (A.step a x) := by
  refine ⟨fun f hf => ?_,h.step_total a x⟩
  rw [← basis]
  exact sum_nonneg fun y _ => mul_nonneg (h.step_pos a x y).le (hf y)

theorem same {i} (hi : A.responsive i = false) (k) : A.word i true k = A.word i false k := by
  simp [word,family,hi,h.fixed i hi]

theorem neutral_step : A.step true (ctrl (d0 m)) = A.step false (ctrl (d0 m)) := by
  rw [step,step,go,go,h.same h.neutral]

end Legal
end Hardware
end Competing.Memory
