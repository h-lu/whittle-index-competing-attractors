module
public import Solutions.Machine.Serial

/-! One body circuit, reused arbitrarily many times with one unary
counter. Each completed invocation costs one more tick for reset. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

namespace Device

variable (D : Device X X)

def fresh (x : X) (n : ℕ) := (n,x,D.start x)

abbrev loop : Device (X × ℕ) X where
  State := ℕ × X × D.State
  start p := D.fresh p.1 p.2
  move s := if D.ready s.2.2 then D.fresh (D.out s.2.2) (s.1-1)
    else (s.1,s.2.1,D.tick s.2.2)
  ready s := decide (s.1 = 0)
  out s := s.2.1
  initial := Simple.snd.pair (Simple.fst.pair (D.initial.comp Simple.fst))
  update := by
    have ht : Simple (fun s : ℕ × X × D.State => s.2.2) := Simple.snd.right
    have ho := D.emit.comp ht
    exact (D.check.comp ht).branch (Simple.fst.dec.pair (ho.pair (D.initial.comp ho)))
      (Simple.fst.pair (Simple.snd.left.pair (D.transition.comp ht)))
  check := Simple.fst.zero
  emit := Simple.snd.left

theorem loop_busy (n : ℕ) (x : X) (s) (hs : D.ready s = false) :
    D.loop.tick (n+1,x,s) = (n+1,x,D.tick s) := by
  simp [tick,loop,hs]

theorem loop_done (n : ℕ) (x : X) (s) (hs : D.ready s = true) :
    D.loop.tick (n+1,x,s) = D.fresh (D.out s) n := by
  simp [tick,loop,hs]

variable {D}
theorem Result.loop_once {x b y} (h : D.Result x b y) (n) :
    ∃ k ≤ b+1, D.loop.tick^[k] (D.fresh x (n+1)) = D.fresh y n := by
  obtain ⟨k,hk,he⟩ := D.lift D.loop.tick (fun s => (n+1,x,s)) (D.loop_busy n x) (D.start x) b
  change D.loop.tick^[k] (D.fresh x (n+1)) = (n+1,x,D.atTime x b) at he
  exact ⟨k+1,by omega,by rw [iterate_succ_apply',he,D.loop_done n x _ h.1,h.2]⟩

theorem runs (x : ℕ → X) {b n : ℕ} (h : ∀ i < n, D.Result (x i) b (x (i+1))) :
    D.loop.Result (x 0,n) (n*(b+1)) (x n) := by
  induction n generalizing x with
  | zero => rw [zero_mul];exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,he⟩ := (h 0 (by omega)).loop_once n
    have hh := ih (fun i => x (i+1)) (fun i hi => h (i+1) (by omega))
    refine Result.later (n := n*(b+1)+k) ?_ (by rw [Nat.succ_mul];omega)
    have he' : D.loop.atTime (x 0,n+1) (n*(b+1)+k) =
        D.loop.atTime (x 1,n) (n*(b+1)) := by
      change D.loop.tick^[_] (D.fresh (x 0) (n+1)) = _
      rw [iterate_add_apply,he];rfl
    rw [Result,he']
    exact hh

end Device
end Competing.Calendar.Machine
