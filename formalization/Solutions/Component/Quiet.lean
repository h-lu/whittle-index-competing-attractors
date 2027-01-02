module
public import Solutions.Component.Alarm

/-! On a persistent residue the alarm can never latch. Maximizing
the marker over the component would contradict the feedback loss. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}

theorem greatest (t) : ∃ x ∈ R.S, ∀ u ∈ R.S, ∀ s, s ≡ t [MOD period n] →
    R.V u s ≤ R.V x t := by
  obtain ⟨x,hx,hm⟩ := R.comp.compact.exists_isMaxOn R.comp.nonempty (R.cv t).continuousOn
  refine ⟨x,hx,fun u hu s he => ?_⟩
  obtain ⟨z,hz,hz'⟩ := R.align_v hu he
  exact hz'.symm.trans_le (hm hz)

theorem least (t) : ∃ x ∈ R.S, ∀ u ∈ R.S, ∀ s, s ≡ t [MOD period n] →
    R.V x t ≤ R.V u s := by
  obtain ⟨x,hx,hm⟩ := R.comp.compact.exists_isMinOn R.comp.nonempty (R.cv t).continuousOn
  refine ⟨x,hx,fun u hu s he => ?_⟩
  obtain ⟨z,hz,hz'⟩ := R.align_v hu he
  exact (hm hz).trans_eq hz'

section Quiet
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)

theorem avg_cont (b : X) (t : ℕ) : Continuous fun z => C.avg (R.row z t) b :=
  (continuous_finsetSum _ fun i _ => R.cr t i).div_const _

theorem no_fire (hc : C.Valid) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (h : ∀ z ∈ R.S, R.row z t C.output = 1) : False := by
  obtain ⟨z,hz,hmax⟩ := R.greatest (t+period C.n)
  have he := R.marker hc hz ht hh
  rw [h z hz,mul_one] at he
  have ht' := (enoughDay _ _).trans ht
  have hh' := R.live_next.mpr hh z hz
  have hu := (R.track hz _).active (t := t+period C.n) (by omega) le_rfl (by linarith)
  have hl := mean_le (v := R.V z) (t := t+period C.n) (by omega) fun r hr =>
    hmax z hz _ hr.same
  have hmul := mul_le_mul_of_nonneg_left (hl.trans (R.unit ..).2) R.delta.le
  linarith only [hmul,he,hu,hl,R.tuned.room.rate',R.par.2,R.delta]

variable (ha : C.Response a)
include ha

theorem ring_alarm (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (h : 6/10 ≤ C.avg (R.row x t) a) (hi : C.group i = a) :
    R.row x (t+period C.n) i = 1 := by
  rw [R.reads,R.signal hx ht hh (hi.trans_ne ha.separate)]
  apply read_one
  have h1 := ha.rearm (R.row_unit x t)
    (fun j => (R.row_unit x (t-half C.n) j).1) hi h
  have h2 := (R.drift_bound hx (ht.trans (Nat.le_add_right ..)) (R.live_next.mpr hh) i).1
  linarith only [h1,h2,R.out_pos x (t+period C.n) i,R.frac.2,
    (Circuit.average_unit (R.row_unit x t) C.inp).2]

theorem alarm_bound (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) : C.avg (R.row x t) a < 6/10 := by
  by_contra! hb
  have ht' := ht.trans (Nat.le_add_right t (period C.n))
  have hh' := R.live_next.mpr hh
  have step (z) (hz : z ∈ R.S) (hp : 6/10 ≤ C.avg (R.row z t) a) :
      6/10 < C.avg (R.row (R.F z) t) a := by
    rw [R.advance_r,Circuit.full_avg (C := C) (a := a) (x := R.row z (t+period C.n)) (fun _ => R.ring_alarm ha hz ht hh hp)];norm_num
  have hl (z) (hz : z ∈ R.S) : 6/10 ≤ C.avg (R.row z t) a :=
    R.comp.above (R.avg_cont a t) step hx hb hz
  refine R.no_fire ha.valid (ht'.trans (Nat.le_add_right ..)) (R.live_next.mpr hh') ?_
  intro z hz
  have hp := Circuit.full_avg (C := C) (a := a) (x := R.row z (t+period C.n)) (fun _ => R.ring_alarm ha hz ht hh (hl z hz))
  rw [R.reads,R.signal hz ht' hh' (C.output_group.trans_ne ha.valid.source.symm),
    ha.output,hp]
  apply read_one
  have hd := (R.drift_bound hz (ht'.trans (Nat.le_add_right ..)) (R.live_next.mpr hh') C.output).1
  linarith only [hd,R.frac.2,R.out_pos z (t+period C.n+period C.n) C.output,
    (Circuit.average_unit (R.row_unit z (t+period C.n)) C.inp).2]

theorem quiet (hx : x ∈ R.S) (hh : R.Live t) : R.row x t C.output = 0 := by
  obtain ⟨s,hs,hs'⟩ := lateDate C.n t (settledDay C.n w)
  have he : t ≡ s+period C.n [MOD period C.n] := hs'.symm.trans (by simp [Nat.ModEq])
  obtain ⟨z,hz,hz'⟩ := R.align_r hx he
  have hl := (R.live_iff hs').mpr hh
  have h0 : R.outgoing z (s+period C.n) C.output = 0 := by
    unfold outgoing Board.extInput
    have hh' : R.B.ext C.output = false := (congrArg C.ext C.output_group).trans ha.external
    rw [hh',ite_eq_right (by decide),zero_mul]
  rw [← hz',R.reads,R.signal hz hs hl (C.output_group.trans_ne ha.valid.source.symm),
    ha.output,h0]
  apply read_zero
  have hd := (R.drift_bound hz (hs.trans (Nat.le_add_right ..)) (R.live_next.mpr hl) C.output).2
  linarith only [hd,R.frac.1,R.alarm_bound ha hz hs hl,
    (Circuit.average_unit (R.row_unit z s) C.inp).1]

end Quiet
end Scene
end Competing.Calendar
