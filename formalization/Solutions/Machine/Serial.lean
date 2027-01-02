module
public import Solutions.Machine.Device

/-! Sequential composition. Reinitialize the second machine from
the output of the first until the latter stops. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]

namespace Device

variable (D : Device X Y) (E : Device Y Z)

def reset (s : D.State) := (s,E.start (D.out s))

theorem set_simple : Simple (D.reset E) :=
  Simple.id.pair (E.initial.comp D.emit)

abbrev serial : Device X Z where
  State := D.State × E.State
  start x := D.reset E (D.start x)
  move s := if D.ready s.1 then (s.1,E.tick s.2) else D.reset E (D.tick s.1)
  ready s := D.ready s.1 && E.ready s.2
  out s := E.out s.2
  initial := (D.set_simple E).comp D.initial
  update := (D.check.comp Simple.fst).branch (Simple.fst.pair (E.transition.comp Simple.snd))
    ((D.set_simple E).comp (D.transition.comp Simple.fst))
  check := (D.check.comp Simple.fst).both (E.check.comp Simple.snd)
  emit := E.emit.comp Simple.snd

theorem serial_first (s) (hs : D.ready s = false) :
    (D.serial E).tick (D.reset E s) = D.reset E (D.tick s) := by
  simp [tick,serial,reset,hs]

theorem serial_next {s} (hs : D.ready s = true) (u) :
    (D.serial E).tick (s,u) = (s,E.tick u) := by
  simp [tick,serial,hs]
  cases E.ready u <;> simp

theorem second_time {s} (hs : D.ready s = true) (y n) :
    (D.serial E).tick^[n] (s,E.start y) = (s,E.atTime y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,D.serial_next E hs,atTime,atTime,iterate_succ_apply']

theorem Result.serial {D : Device X Y} {E : Device Y Z} {x n y m z}
    (h : D.Result x n y) (g : E.Result y m z) : (D.serial E).Result x (n+m) z := by
  obtain ⟨k,hk,he⟩ := D.lift (D.serial E).tick (D.reset E) (D.serial_first E) (D.start x) n
  change (D.serial E).tick^[k] ((D.serial E).start x) =
    (D.atTime x n,E.start (D.out (D.atTime x n))) at he
  rw [h.2] at he
  refine Result.later (n := k+m) ?_ (by omega)
  unfold Result at *
  rw [atTime,add_comm k,iterate_add_apply,he,D.second_time E h.1]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.1,g.1⟩,g.2⟩

end Device
end Competing.Calendar.Machine
