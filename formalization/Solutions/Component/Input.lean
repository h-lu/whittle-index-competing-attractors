module
public import Solutions.Component.Inactive

/-! The constant weak reading at the opposite phase supplies
exactly the same offset to every input copy and receiver. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

theorem from_other {i : Fin n} {k : Step n} (ht : span n ≤ t)
    (hk : residue k = half n + slot i.succ) :
    back (t+slot i.succ) k ≡ t+half n [MOD period n] := by
  have hh := reached (k := k) (show span n ≤ t+slot i.succ by omega)
  unfold reaches at hh
  rw [hk,← add_assoc] at hh
  have he := Nat.ModEq.rfl.add_right_cancel hh.symm
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n := period n) (half n))
  have hp : t+half n+half n ≡ t [MOD period n] := by
    rw [← show t+period n = t+half n+half n by unfold period;omega]
    simp [Nat.ModEq]
  exact he.trans hp.symm

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

def budget (t : ℕ) := 1/2 - R.β/w + R.mark (t+half n)/1000000

theorem budget_unit (t) : R.budget t ∈ Set.Icc (0:ℝ) 1 := by
  unfold budget
  constructor <;> linarith [R.frac.1,R.frac.2,(R.mark_unit (t+half n)).1,(R.mark_unit (t+half n)).2]

end Scene

namespace Scene
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)

variable (ha : C.Response a)
include ha

theorem budget_same (he : s ≡ t [MOD period C.n]) : R.budget s = R.budget t := by
  rw [budget,budget,R.same ha (he.add_right _)]

theorem faint_eq (hx : x ∈ R.S) (ht : span C.n ≤ t) (i : Fin C.n) :
    faint i (R.V x) (t+slot i.succ) = R.mark (t+half C.n) := by
  refine avg_eq (by have := half_pos C.n;omega)
    (by unfold period;have := slot_lt i.succ;omega) fun k hk => ?_
  rw [comp_apply,R.mark_eq ha hx (from_other ht hk),read_of_mem (R.mark_unit _)]

theorem out_eq (hx : x ∈ R.S) (ht : span C.n ≤ t) (i : Fin C.n) :
    R.outgoing x t i = (if C.ext (C.group i) then 12 else 0 : ℝ)*g₂ (R.mark t) := by
  have he : external i (R.V x) (t+slot i.succ) = g₂ (R.mark t) := by
    refine avg_eq (slot_pos i) (period_lt _) fun k hk => ?_
    rw [comp_apply,R.mark_eq ha hx (from_slot ht hk)]
  rw [outgoing,Board.extInput,he];rfl

theorem offset (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t) (hh : R.Live t) (i) :
    R.drift x t i = R.mark (t+half C.n)/1000000 := by
  rw [R.drift_eq hx ht hh,R.faint_eq ha hx (by have := enoughDay C.n w;omega)]

variable (hp : C.ext C.inp = false)
include hp

theorem budget_pre (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t) (hh : R.Live t)
    (hi : C.group i = C.inp) : R.pre x t i = R.budget t := by
  rw [R.budget_read ha.valid hp hx ht hh hi,R.offset ha hx ht hh];rfl

theorem input_row (hx : x ∈ R.S) (hh : R.Live t) (hi : C.group i = C.inp) :
    R.row x t i = R.budget t := by
  obtain ⟨s,hs,he⟩ := lateDate C.n t (settledDay C.n w)
  obtain ⟨u,hu,hu'⟩ := R.align_r hx he.symm
  rw [← hu',R.reads,R.budget_pre ha hp hu hs ((R.live_iff he).mpr hh) hi,
    read_of_mem (R.budget_unit _),R.budget_same ha he]

theorem inp_avg (hx : x ∈ R.S) (hh : R.Live t) :
    C.avg (R.row x t) C.inp = R.budget t :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (Circuit.avg_bound fun i hi => by
    rw [R.input_row ha hp hx hh hi,sub_self,abs_zero]))

theorem compensated (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (hi : C.group i ≠ C.inp) :
    R.pre x (t+period C.n) i =
      C.net (R.row x t) (R.row x (t-half C.n)) i +
      (if C.ext (C.group i) then 12 else 0 : ℝ)*g₂ (R.mark t) := by
  have he : t+period C.n ≡ t [MOD period C.n] := by simp [Nat.ModEq]
  rw [R.signal hx ht hh hi,R.offset ha hx (ht.trans (Nat.le_add_right ..)) (R.live_next.mpr hh),
    R.out_eq ha hx (by have := enoughDay C.n w;omega),R.inp_avg ha hp hx hh,budget,
    R.same ha he,R.same ha (he.add_right _)]
  ring

end Scene
end Competing.Calendar
