module
public import Solutions.Colony.Complement

/-! Single-label equality for every pair of compatible tests at the next
date, proved before conditioning on any future resets. -/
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
variable {P : Plan m p} {R : ℕ → Prop} {x y : Node m p} {a b : Bool}

def Opposed (R : ℕ → Prop) (t : ℕ) (x y : Node m p) (a b : Bool) :=
  if lane x then FlipChoice R t a b else a = normal x ∧ b = normal y

namespace Mirror

theorem flat_test {f g : Node m p → ℚ} (hf : ∀ x y, Mirror R t x y → f x = g y)
    (a b : Bool) :
    flat _ (fun w => f (slot a w 0)) = flat _ (fun w => g (slot b w 0)) := by
  rw [← flat_equiv (Birth.rev p) (fun w => g (slot b w 0))]
  exact congrArg _ (funext fun w => hf _ _ (.words _ _ _ _ _ (fun _ _ => rfl)))

theorem go (h : P.Admissible) (hc : Consistent P R) (he : Mirror R t x y)
    (ha : Opposed R t x y a b) {f g : Node m p → ℚ}
    (hf : ∀ x y, Mirror R (t+1) x y → f x = g y) :
    P.device.go a x f = P.device.go b y g := by
  cases he with
  | c hi hj =>
    rw [Opposed,ite_eq_left ((lane_ctrl _).mpr hi)] at ha
    exact reflect_birth h hc hi hj ha hf
  | d hi =>
    simp only [Opposed,lane_ctrl,hi,reduceCtorEq,↓reduceIte,normal] at ha
    rw [ha.1,Hardware.go,Hardware.go,Hardware.word,h.reference hi,Mass.push_apply,Mass.push_apply]
    exact flat_test hf _ _
  | low hi =>
    have hl : ¬lane (spare : Node m p) := by simp [lane_iff]
    simp only [Opposed,ite_eq_right hl,normal,hi] at ha
    rw [ha.2,Hardware.go,Hardware.go,Hardware.word,h.reference hi,Mass.push_apply,Mass.push_apply]
    exact flat_test hf _ _
  | free b => exact free_test hf
  | words a b u v k hl =>
    rw [Hardware.go,Hardware.go]
    split
    · refine hf _ _ (.words _ _ _ _ _ fun l h => hl l ⟨?_,?_⟩)
      · have := h.1;simp only [Fin.le_def] at *;omega
      have ⟨h₀,h₁⟩ := h
      simp only [Fin.le_def] at h₀
      rwa [show t+1+(l.val-(k.val+1)) = t+(l.val-k.val) by omega] at h₁
    exact free_test hf

theorem step (h : P.Admissible) (hc : Consistent P R) (he : Mirror R t x y)
    (ha : Opposed R t x y a b) :
    Chance.Link (Mirror R (t+1)) (kernel h a x) (kernel h b y) := by
  apply Chance.Link.ext
  intro f g hf
  rw [kernel,kernel,Chance.cast_E,Chance.cast_E,Hardware.step_apply,Hardware.step_apply,
    restore h.legal hf,he.go h hc ha hf]

end Mirror

end Colony
end Competing
