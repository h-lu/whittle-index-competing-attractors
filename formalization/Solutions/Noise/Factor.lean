module
public import Solutions.Noise.Day
public import Solutions.Chance.Refresh

/-! Refresh one reservoir row while keeping all controller and reset draws fixed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Real
namespace Noise
variable {m p N K t u : ℕ} {P : Plan m p}

variable (h : P.Admissible) {T : ℕ}

def pair (r : Fin N → Back m p) (c : Fin N → Bool) := fun i => (r i,c i)
def sample (N : ℕ) := Chance.batch fun _ : Fin N => Colony.coin

theorem spread (N : ℕ) :
    day h N = (Chance.batch fun _ : Fin N => background h).bind fun r =>
      (sample N).map (pair r) := by
  simp only [day,source,← Chance.batch_bind]
  refine congrArg _ (funext fun r => ?_)
  exact (Chance.batch_map _ (fun i => Prod.mk (r i))).symm

theorem depends (r s : Fin N → Back m p) (c : Fin N → Bool) :
    amount P (pair r c) = amount P (pair s c) := rfl

theorem marginal (f : ℝ → ℝ) (r : Fin N → Back m p) :
    (sample N).E (fun c => f (amount P (pair r c))) =
      (day h N).E (fun z => f (amount P z)) := by
  rw [spread,Chance.E_bind]
  symm
  exact (Chance.congr _ (g := fun _ => (sample N).E fun c => f (amount P (pair r c)))
    (fun _ => rfl)).trans (Chance.const _ _)

def skips (t : ℕ) (F : Film m p N → Prop) :=
  ∀ z r c e, F (update z t (pair r c)) ↔ F (update z t (pair r e))

theorem factor (ht : t < T) {F : Film m p N → Prop} (hf : skips t F)
    (g : ℝ → Prop) :
    (reel h N T).pr (fun z => F z ∧ g (Z P z (t+1))) =
    (reel h N T).pr F * (day h N).pr (fun y => g (amount P y)) := by
  rw [Chance.pr,reel,Chance.refresh _ _ ht,Chance.pr,Chance.refresh _ _ ht (fun z => Chance.ind (F z)),
    ← Chance.right]
  apply Chance.congr
  intro z
  rw [spread,Chance.E_bind,Chance.E_bind,← Chance.right]
  apply Chance.congr
  intro r
  rw [Chance.E_map,Chance.E_map]
  let a := Chance.ind (F (update z t (pair r (fun _ => false))))
  have he (c) : Chance.ind (F (update z t (pair r c))) = a :=
    congrArg _ (propext (hf z r c _))
  simp only [Chance.meet,he,Z,Nat.add_sub_cancel,update_self,Chance.mul,Chance.const]
  rw [← spread h]
  exact congrArg (a * ·) (marginal h (fun x => Chance.ind (g x)) r)

theorem on_day (ht : t < T) (g : ℝ → Prop) :
    (reel h N T).pr (fun z => g (Z P z (t+1))) =
    (day h N).pr (fun y => g (amount P y)) :=
  Chance.coord (day h N) _ ht (fun z => Chance.ind (g (amount P z)))

end Noise
end Competing
