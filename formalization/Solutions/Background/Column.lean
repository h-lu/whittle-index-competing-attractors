module
public import Solutions.Colony.Reflection
public import Solutions.Chance.Chernoff

/-! An open-loop trajectory for one label. The schedule can specify
an independent choice for every possible controller at each date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}

abbrev Choices (m p : ℕ) := ℕ → Node m p → Bool
abbrev Data (m p : ℕ) := ℕ → Draw m p

def path (P : Plan m p) (a : Choices m p) (z : Data m p) : ℕ → Node m p
  | 0 => pool false
  | t+1 => let x := path P a z t
           tick P (z t) (a t x) x

@[simp] theorem init (P : Plan m p) (a : Choices m p) (z) : path P a z 0 = pool false := rfl
theorem step (P : Plan m p) (a : Choices m p) (z t) :
    path P a z (t+1) = tick P (z t) (a t (path P a z t)) (path P a z t) := rfl

theorem past (P : Plan m p) (a : Choices m p) (t : ℕ) :
    Chance.past t (fun z => path P a z t) := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih =>
    intro z w h
    dsimp only
    rw [step,step,h t (by omega),show path P a z t = path P a w t from ih fun i hi => h i (by omega)]

def changeAt (P : Plan m p) (k : Age p) (a : Bool) : Node m p → ℚ
  | ctrl i => if a = ref i then 0 else P.line i k
  | _ => 0

variable (h : P.Admissible)
include h
theorem response (k : Age p) (a : Bool) (z : Node m p) :
    P.device.step a z (P.device.iterate k.val readTest) =
    P.device.iterate (k.val+1) readTest z + changeAt P k a z := by
  unfold Hardware.iterate
  rw [iterate_succ_apply']
  change _ = P.device.step (normal z) z (P.device.iterate k.val readTest) + _
  cases z with
  | ctrl i =>
    have he := P.device.step_diff i (P.device.iterate k.val readTest)
    rw [h.legal.effect_read,h.slope_eq] at he
    simp only [changeAt,normal]
    cases a <;> cases hr : ref i <;> simp [hr] at he ⊢ <;> linarith
  | _ => simp [changeAt];rfl

theorem conditional (a : Choices m p) (f : Node m p → ℚ) (ht : t < u) :
    (column h u).E (fun z => (f (path P a z (t+1)):ℝ)) =
    (column h u).E (fun z => (P.device.step (a t (path P a z t)) (path P a z t) f : ℝ)) := by
  have hu := past P a (t+1)
  have hv := past P a t
  rw [column,Chance.truncate _ _ (hu.comp (fun x => (f x:ℝ))) ht,
    Chance.truncate _ _ (hv.comp (fun x => (P.device.step (a t x) x f:ℝ))) ht.le,
    Chance.step]
  apply Chance.congr
  intro z
  rw [← transition_test h]
  exact Chance.congr _ fun e => by
    rw [step,update_self,show path P a (update z t e) t = path P a z t from
      hv fun i hi => update_of_ne hi.ne ..]

end Background
end Competing
