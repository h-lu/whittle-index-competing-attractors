module
public import Solutions.Kick.Room

/-! Splice a single ranked update into the physical trajectory;
the earlier periodic history is retained for the delay equation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar.Kick
variable {n t : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {x : Fin n → ℝ}
  {B : Board n} {v : Values n}

def splice {Y : Type*} (f g : Y → Y) (o : ℕ → Y) (a t : ℕ) :=
  if t ≤ a then o t else f^[t-(a+1)] (g (o a))

theorem splice_step {Y : Type*} {f g : Y → Y} {o : ℕ → Y} {a t : ℕ}
    (ho : ∀ u, f (o u) = o (u+1)) :
    splice f g o a (t+1) = (if t = a then g else f) (splice f g o a t) := by
  rcases lt_trichotomy t a with hl|rfl|hr
  · simp [splice,hl.le,hl.ne,show t+1 ≤ a from hl,ho]
  · simp [splice]
  simp only [splice,ite_eq_right hr.ne',ite_eq_right hr.not_ge,
    ite_eq_right (by omega : ¬ t+1 ≤ a),show t+1-(a+1) = t-(a+1)+1 by omega,
    Function.iterate_succ_apply']

def path (P : Layout n) (w δ ε θ) (x : Fin n → ℝ) (v : Values n) :=
  let D := (((P.board w δ).apparatus ε θ).arm v).real
  splice (D.fluid (1/2)) (D.rankedMean (kick (2*n) (memory n)) (1/2))
    (orbit P w δ ε θ (1/2) x) (date n)

def cutoff (B : Board n) (ε θ) (z : ℕ → Space n) :=
  (B.apparatus ε θ).y (1/2) ∘ z

def activated (y : ℕ → ℝ) (t : ℕ) := read (-y t)

structure Run (B : Board n) (ε : ℚ) (θ : Trim n) (z : ℕ → Space n) : Prop where
  device : B.Built ε θ
  simplex : ∀ t, Competing.simplex (z t)
  follows : ∀ t, device.legal.follows (1/2) z
    (insert n (activated (cutoff B ε θ z))) t

variable (h : Cycle P w δ ε θ (1/2) x) (v : Values n)
include h

omit h in
theorem old_state (ht : t ≤ date n) :
    path P w δ ε θ x v t = orbit P w δ ε θ (1/2) x t := ite_eq_left ht

theorem later_state (ht : date n < t) :
    let D := (((P.board w δ).apparatus ε θ).arm v).real
    path P w δ ε θ x v t = (D.fluid (1/2))^[t-(date n+1)]
      (D.rankedMean (kick (2*n) (memory n)) (1/2) (orbit P w δ ε θ (1/2) x (pulse n))) := by
  rw [path,splice,ite_eq_right ht.not_ge,h.periodic (phase n)]

theorem path_step (t) :
    let D := (((P.board w δ).apparatus ε θ).arm v).real
    let z := path P w δ ε θ x v
    z (t+1) = (if t = date n then D.rankedMean (kick (2*n) (memory n)) (1/2)
      else D.fluid (1/2)) (z t) :=
  splice_step (o := orbit P w δ ε θ (1/2) x) (h.step v)

theorem path_good (t) :
    simplex (path P w δ ε θ x v t) ∧
      ((P.board w δ).apparatus ε θ).Preset (path P w δ ε θ x v t) := by
  have hg := h.built.legal.stochastic v
  induction t with
  | zero => rw [old_state v (Nat.zero_le _)];exact ⟨h.simplex _,h.preset _⟩
  | succ t ih =>
    rw [path_step h v]
    split
    · exact ⟨Arm.ranked_valid hg ih.1 _ _,Hardware.preset_driven v _ _ _ ih.1⟩
    exact ⟨Arm.fluid_simplex hg _ ih.1,Hardware.preset_fluid v _ _ ih.1 _⟩

theorem path_run : Run (P.board w δ) ε θ (path P w δ ε θ x v) := by
  refine ⟨h.built,fun t => (path_good h v t).1,fun t => ?_⟩
  obtain ⟨hs,hp⟩ := path_good h v t
  rw [Hardware.Legal.follows,path_step h v,insert]
  split
  next he =>
    subst t
    have hr := h.room
    rw [← old_state (P := P) (w := w) (δ := δ) (ε := ε) (θ := θ) v le_rfl] at hr
    exact h.built.legal.kick_mean v hs hp hr
  exact h.built.legal.regular_mean v hs hp _

end Competing.Calendar.Kick
