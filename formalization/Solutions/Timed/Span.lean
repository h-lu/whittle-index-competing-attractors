module
public import Solutions.Timed.Boost

/-! The divided clock preserves the complete signal throughout a tick. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Timer
namespace Timed


def Span (p : Play) (x : State) (n : ℕ) (y : State) :=
  step^[n] x = y ∧ ∀ j < n, observe (step^[j] x) = signal p

variable {x y z : State} {p : Play} {n m : ℕ}

theorem Span.follow (h : Span p x n y) (g : Span p y m z) : Span p x (n+m) z := by
  refine ⟨by rw [add_comm,iterate_add_apply,h.1,g.1],?_⟩
  intro j hj
  by_cases t : j < n
  · exact h.2 j t
  rw [show j = j-n+n by omega,iterate_add_apply,h.1]
  exact g.2 _ (by omega)

theorem Span.recast (h : Span p x n y) (he : n = m) : Span p x m y := he ▸ h

def active (p : Play) (i a b : ℕ) : State := .inr (p,i,a,b)

theorem once (p i a b) : Span p (active p i a b) 1 (pace (p,i,a,b)) := by
  refine ⟨rfl,fun j hj => ?_⟩
  rw [show j = 0 by omega]
  rfl

theorem raise (p i a b) : Span p (active p i a b) a (active p i 0 (b+8*a)) := by
  induction a generalizing b with
  | zero => simp [Span]
  | succ a ih =>
    have h : Span p (active p i (a+1) b) 1 (active p i a (b+8)) := by
      simpa [pace,active] using once p i (a+1) b
    rw [show b+8*(a+1) = b+8+8*a by omega]
    exact (h.follow (ih (b+8))).recast (by omega)

theorem release (p i a) : Span p (active p i a 0) (delay i a) (embed (play p)) := by
  induction i generalizing a with
  | zero =>
    have h : Span p (active p 0 0 (0+8*a)) 1 (embed (play p)) := by
      simpa [pace] using once p 0 0 (0+8*a)
    exact (raise ..).follow h
  | succ i ih =>
    have h : Span p (active p (i+1) 0 (0+8*a)) 1 (active p i (8*a) 0) := by
      simpa [pace,active] using once p (i+1) 0 (0+8*a)
    exact ((raise ..).follow h).follow (ih _)

theorem stretch (p) : Span p (embed (showWord p)) (factor p.1.1) (embed (play p)) :=
  release p (p.1.1-1) 1

end Timed
end Competing.Calendar.Machine
