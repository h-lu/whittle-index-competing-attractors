module
public import Solutions.Machine.Digital

/-! A fixed finite system of clipped affine circuits may take an
input-dependent number of steps. Once ready, every register freezes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

structure Device (X Y : Type) [Reg X] [Reg Y] where
  State : Type
  [reg : Reg State]
  start : X → State
  move : State → State
  ready : State → Bool
  out : State → Y
  initial : Simple start
  update : Simple move
  check : Simple ready
  emit : Simple out

attribute [instance] Device.reg

namespace Device
variable (D : Device X Y)

def tick (s : D.State) : D.State := if D.ready s then s else D.move s
def atTime (x : X) (n : ℕ) := D.tick^[n] (D.start x)

def Result (x : X) (n : ℕ) (y : Y) : Prop :=
  D.ready (D.atTime x n) = true ∧ D.out (D.atTime x n) = y

theorem transition : Simple D.tick := D.check.branch Simple.id D.update

theorem frozen {s : D.State} (hs : D.ready s = true) (k : ℕ) :
    D.tick^[k] s = s :=
  iterate_fixed (show D.tick s = s by rw [tick,ite_eq_left hs]) k

theorem Result.later {D : Device X Y} {x n y} (h : D.Result x n y) {m} (hm : n ≤ m) :
    D.Result x m y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : D.atTime x (n+k) = D.atTime x n := by
    rw [add_comm,atTime,iterate_add_apply]
    exact D.frozen h.1 k
  rw [Result,he];exact h

theorem lift {T : Type} (f : T → T) (g : D.State → T)
    (hg : ∀ s, D.ready s = false → f (g s) = g (D.tick s)) (s) (n : ℕ) :
    ∃ k ≤ n, f^[k] (g s) = g (D.tick^[n] s) := by
  induction n generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    cases h : D.ready s
    · obtain ⟨k,hk,he⟩ := ih (D.tick s)
      exact ⟨k+1,by omega,by rw [iterate_succ_apply,iterate_succ_apply D.tick,hg s h,he]⟩
    exact ⟨0,by omega,by rw [D.frozen h,iterate_zero_apply]⟩

def pure {f : X → Y} (h : Simple f) : Device X Y where
  State := X
  start := id
  move := id
  ready := fun _ => true
  out := f
  initial := Simple.id
  update := Simple.id
  check := Simple.bool _
  emit := h

theorem instant {f : X → Y} (h : Simple f) (x) : (pure h).Result x 0 (f x) :=
  ⟨rfl,rfl⟩

def map {f : Y → Z} (h : Simple f) : Device X Z where
  State := D.State
  start := D.start
  move := D.move
  ready := D.ready
  out := fun s => f (D.out s)
  initial := D.initial
  update := D.update
  check := D.check
  emit := h.comp D.emit

theorem Result.map {D : Device X Y} {x n y} (hr : D.Result x n y)
    {f : Y → Z} (h : Simple f) : (D.map h).Result x n (f y) := ⟨hr.1,congrArg f hr.2⟩

def pair (E : Device X Z) : Device X (Y × Z) where
  State := D.State × E.State
  start x := (D.start x,E.start x)
  move s := (D.tick s.1,E.tick s.2)
  ready s := D.ready s.1 && E.ready s.2
  out s := (D.out s.1,E.out s.2)
  initial := D.initial.pair E.initial
  update := (D.transition.comp Simple.fst).pair (E.transition.comp Simple.snd)
  check := (D.check.comp Simple.fst).both (E.check.comp Simple.snd)
  emit := (D.emit.comp Simple.fst).pair (E.emit.comp Simple.snd)

theorem pair_tick (E : Device X Z) (s : D.State × E.State) :
    (D.pair E).tick s = (D.tick s.1,E.tick s.2) := by
  change (if D.ready s.1 && E.ready s.2 then s else (D.tick s.1,E.tick s.2)) = _
  by_cases he : (D.ready s.1 && E.ready s.2) = true
  · rw [ite_eq_left he]
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
    rw [tick,tick,ite_eq_left h₁,ite_eq_left h₂]
  rw [ite_eq_right he]

theorem pair_time (E : Device X Z) (x n) :
    (D.pair E).atTime x n = (D.atTime x n,E.atTime x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold atTime at *
    rw [iterate_succ_apply',ih,D.pair_tick,iterate_succ_apply',iterate_succ_apply' E.tick]

theorem Result.pair {D : Device X Y} {E : Device X Z} {x n y z}
    (h : D.Result x n y) (g : E.Result x n z) : (D.pair E).Result x n (y,z) := by
  rw [Result,pair_time]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.1,g.1⟩,Prod.ext h.2 g.2⟩

end Device
end Competing.Calendar.Machine
