module
public import Solutions.Component.Copies

/-! The exact logical preclip value, with physical copies and
compensation removed. The cross input is from the older half-period. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Circuit
variable {X : Type} [Fintype X] (C : Circuit X)

def argument (z y : X → ℝ) (m : ℝ) (b : X) :=
  (∑ g, (C.intended g b:ℝ)*z g) + C.weighted y b true - C.cost b +
  (if C.ext b then 12 else 0 : ℝ)*g₂ m

theorem actual {C : Circuit X} (h : C.Valid) (z y : X → ℝ) (m) (i) :
    C.net (C.clone z) (C.clone y) i + (if C.ext (C.group i) then 12 else 0 : ℝ)*g₂ m =
    C.argument z y m (C.group i) := by
  have hs : (∑ g, (C.intended g (C.group i):ℝ) * C.feed (C.clone z) g i) =
      ∑ g, (C.intended g (C.group i):ℝ)*z g := by
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : g = C.fire
    · have he : C.intended g (C.group i) = 0 := by
        simp [hg,intended,h.terminal,h.source.symm]
      rw [he,Rat.cast_zero,zero_mul,zero_mul]
    have := Valid.more hg
    have := C.minimum g i
    rw [C.feed_clone z g i (by omega)]
  rw [net,h.cloned,hs,argument]

def first (b : X) : Fin C.n := C.assign.symm (C.origin b)
@[simp] theorem first_group (b) : C.group (C.first b) = b := by
  rw [first,group,Equiv.apply_symm_apply];rfl

end Circuit

theorem pair_shift (n t) : t+half n ≡ t [MOD half n] := by simp [Nat.ModEq]
theorem pair_wrap (n t) : t+half n+half n ≡ t [MOD period n] := by
  rw [show t+half n+half n = t+period n by unfold period;omega]
  simp [Nat.ModEq]
theorem cross_phase (ht : half n ≤ t) : t-half n ≡ t+half n [MOD period n] := by
  have hh := pair_wrap n (t-half n)
  rw [Nat.sub_add_cancel ht] at hh;exact hh.symm

namespace Scene
variable (R : Scene P w δ ε θ v q) {x u : Space n}
theorem match_rows (hx : x ∈ R.S) (he : t ≡ s [MOD period n]) :
    ∃ u ∈ R.S, ∀ r, R.row u (s+r) = R.row x (t+r) := by
  obtain ⟨u,hu,h⟩ := R.align hx he
  refine ⟨u,hu,fun r => ?_⟩
  funext i
  have hh : R.orbit u (s+r+slot i.succ) = R.orbit x (t+r+slot i.succ) := by
    rw [add_assoc,add_assoc t,add_comm s,add_comm t,orbit,orbit,iterate_add_apply _ _ s,iterate_add_apply _ _ t]
    exact congrArg ((R.D.fluid q)^[r+slot i.succ]) h
  change R.B.z i (R.Y u (s+r+slot i.succ)) = _
  rw [Y,hh];rfl

section
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)


def act (x : Space C.n) (t) := C.avg (R.row x t)
theorem act_unit (x t b) : R.act x t b ∈ Set.Icc (0:ℝ) 1 :=
  Circuit.average_unit (R.row_unit x t) b
theorem act_cont (t b) : Continuous fun x => R.act x t b := R.avg_cont b t
theorem align_act (hx : x ∈ R.S) (he : t ≡ s [MOD period C.n]) :
    ∃ u ∈ R.S, R.act u s = R.act x t := by
  obtain ⟨u,hu,h⟩ := R.align_r hx he
  exact ⟨u,hu,congrArg C.avg h⟩

theorem off (hx : x ∈ R.S) (ht : R.Side t) (hn : ¬ R.Live t) : R.act x t = 0 := by
  funext b
  simp [act,R.dormant hx ht hn,Circuit.avg]

variable (ha : C.Response a) (hp : C.ext C.inp = false) (hc : C.NoCrossSelf)
include ha hp hc

theorem physical (hx : x ∈ R.S) (ht : R.Side t) (i) :
    R.row x t i = R.act x t (C.group i) :=
  congrFun (R.cloned ha hp hc hx ht) i

theorem raw_eq (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) (hi : C.group i ≠ C.inp) :
    R.pre x (t+period C.n) i =
      C.argument (R.act x t) (R.act x (t-half C.n)) (R.mark t) (C.group i) := by
  have hu : half C.n ≤ t := by
    have hs := (enoughDay _ _).trans ht
    unfold span period at hs;omega
  have hv := R.side_mod (R.side hh) ((shrink (cross_phase hu)).trans (pair_shift ..))
  rw [R.compensated ha hp hx ht hh hi,R.cloned ha hp hc hx (R.side hh),
    R.cloned ha hp hc hx hv,Circuit.actual ha.valid]
  rfl

theorem update (hx : x ∈ R.S) (hh : R.Live t) :
    ∃ u ∈ R.S, ∀ b, b ≠ C.inp →
      R.act (R.F x) t b =
        read (C.argument (R.act x t) (R.act u (t+half C.n)) (R.mark t) b) := by
  obtain ⟨s,hs,he⟩ := lateDate C.n t (settledDay C.n w)
  obtain ⟨y,hy,hz⟩ := R.match_rows hx he.symm
  have hf := (R.live_iff he).mpr hh
  have hu : half C.n ≤ s := by
    have hh' := (enoughDay _ _).trans hs
    unfold span period at hh';omega
  obtain ⟨u,hu,hu'⟩ := R.align_act hy ((cross_phase hu).trans (he.add_right _))
  have hy' : R.act y s = R.act x t := congrArg C.avg (by simpa using hz 0)
  refine ⟨u,hu,fun b hb => ?_⟩
  have hj := R.physical ha hp hc (R.comp.maps hx) (R.side hh) (C.first b)
  rw [C.first_group] at hj
  rw [← hj,R.advance_r,← hz (period C.n),R.reads,R.raw_eq ha hp hc hy hs hf
    ((C.first_group b).trans_ne hb),C.first_group,hy',R.same ha he,hu']

end
end Scene
end Competing.Calendar
