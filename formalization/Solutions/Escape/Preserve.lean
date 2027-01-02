module
public import Solutions.Escape.Single

/-! A sufficiently small shift preserves the entire pattern of
marker activations on a terminal orbit. The transfer is positive in
the reading, so empty residues cannot restart. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {R : Scene P w δ ε θ v q} {x : Space n} {y : ℕ → ℝ} {k : ℕ} {e r₀ : ℝ}

section
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  {R : Scene C.layout w δ ε θ v q}

variable (h : R.Sink x) (ha : C.Response a)
include h ha

theorem Sink.high (hh : R.Live t) (ht : lateMark C.n w ≤ t) :
    R.Y x t = -1-(δ:ℝ)-R.β := by
  have hv : mean C.n (R.V x) t = 1 := by
    refine mean_flat (by have := mark_bounds C.n w;omega) fun s hs => ?_
    exact (R.mark_eq ha h.1 hs.same).trans (h.one ha hh)
  have he := R.alone ha h.1 ht hh
  rw [hv] at he
  linarith

theorem Sink.pattern (hp : R.Shifted x k ((δ:ℝ)/2) e y)
    (hk : lateMark C.n w ≤ k) : amount y = R.V x := by
  have hh := mark_bounds C.n w
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < k
    · rw [amount,hp.prior ht];rfl
    by_cases hl : R.Live t
    · have hv := hp.close t
      rw [h.high ha hl (by omega)] at hv
      rw [R.mark_eq ha h.1 Nat.ModEq.rfl,h.one ha hl]
      exact read_one (by linarith [(abs_lt.mp hv).2,R.par.1,R.delta])
    rw [R.dead hl h.1]
    refine le_antisymm (le_of_not_gt fun hz => ?_) (read_le _).1
    have hm : mean C.n (amount y) t = 0 := by
      refine mean_flat (by omega) fun s hs => (ih _ hs.lt).trans
        (R.dead (mt (R.live_iff hs.same).mp hl) h.1)
    have hu := hp.ceiling (by omega) hz
    rw [hm] at hu
    split at hu <;> linarith [R.delta,R.par.2,hp.positive]

end

theorem Shifted.gate_near (hp : R.Shifted x k ((δ:ℝ)/2) e y) (t i) :
    |R.B.raw i (y (t+slot i.succ)) - R.pre x t i| < 1/40 := by
  rw [pre,Board.raw,Board.raw,← sub_div,sub_sub_sub_cancel_right,abs_div,show (R.B.lam:ℝ) = w from rfl,abs_of_pos
    R.tuned.room.real,div_lt_iff₀ R.tuned.room.real]
  linarith [R.tuned.room.rate',hp.close (t+slot i.succ)]

theorem Shifted.slot_route (hp : R.Shifted x k ((δ:ℝ)/2) e y)
    (ht : settledDay n w ≤ t) (hh : amount y t = 1) (l : Label n) :
    Active l (amount y) (t+slot l) ∧ Slots l y (t+slot l) := by
  have h1 := slot_lt l
  have h2 : slot l ≤ span n := by unfold span period;omega
  exact (hp.track _).routed_pair (R.tuned.near e hp.small) R.built.safe
    (R.tuned.narrow' e hp.positive.le hp.small) (by unfold settledDay at ht;omega)
    le_rfl (u := t) (by omega) (by omega) (by omega) (by rw [hh];norm_num) Nat.ModEq.rfl

theorem Shifted.empty_row (hp : R.Shifted x k ((δ:ℝ)/2) e y)
    (hv : amount y = R.V x) (ht : steady n ≤ t) (hh : R.Side t) (hn : ¬R.Live t) :
    rows (R.B.gates y) t = 0 := by
  funext i
  unfold steady margin at ht
  have hl : y (t+slot i.succ) < 81/10 := by
    by_contra! h
    obtain ⟨l,j,hl,hv'⟩ := (hp.track (t+slot i.succ)).high (R.tuned.near e hp.small)
      (by omega) le_rfl h
    rw [hv] at hv'
    have hs := R.live hp.source (t := back (t+slot i.succ) l) (by linarith)
    have hj := reached (k := l) (show span n ≤ t+slot i.succ by omega)
    unfold reaches at hj
    rw [hl] at hj
    obtain ⟨b,hb,hb'⟩ := hh
    have he := hb'.trans (R.paired hb hs)
    have hij := he.add_left_cancel (shrink hj)
    rw [← hij.eq_of_lt_of_lt (slot_lt _) (slot_lt _)] at hj
    have h₀ : t ≡ back (t+slot i.succ) l [MOD period n] :=
      Nat.ModEq.rfl.add_right_cancel hj
    exact hn ((R.live_iff h₀).mpr hs)
  exact read_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hl.le.trans (Board.bottom_bound R.built.valid R.built.safe i))) R.built.valid.lam.le)

end Scene
end Competing.Calendar
