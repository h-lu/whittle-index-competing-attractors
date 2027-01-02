module
public import Solutions.Kick.Small

/-! Lower bounds on marker activation. Before the kick the samples
are full. During the pulse the average delay pays for the maximum
upward shift in the reading. Afterwards each update loses at most
one gate width relative to its preceding minimum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar.Kick
variable {X : Type} [Fintype X] {C : Circuit X} {w κ δ : ℚ}
    {v y : ℕ → ℝ} {t u : ℕ}

namespace Trial
variable (h : Trial (C.layout.board w δ) v y) (hc : C.Valid)
include h hc

theorem primary (ht : date C.n < t) (hp : Single C.n v y t)
    (he : t ≡ 0 [MOD period C.n]) :
    let B := C.layout.board w δ
    y t = δ - (1+2*(δ:ℝ))*mean C.n v t +
      (w:ℝ)/4 * takeAt (B.gates y) t 0 false C.output + bonus B t := by
  have he' : t ≡ slot (0 : Label C.n) [MOD half C.n] := by rw [slot_zero];exact shrink he
  obtain ⟨ha,hs⟩ := hp.impulse ((before _).trans ht.le) he'
  have hh := hc.marker_eq h.valid h.safe ha hs 0
  dsimp only at hh
  rw [Board.marker,sub_zero,h.delayed t ht] at hh
  exact hh

theorem lower (ht : date C.n < t) (hp : Single C.n v y t)
    (he : t ≡ 0 [MOD period C.n]) :
    mean C.n v t - δ - w/4 - bonus (C.layout.board w δ) t ≤ v t := by
  have hs := (before C.n).trans ht.le
  have hu := mean_unit (v := v) hs (fun _ _ => h.unit _)
  let z := takeAt ((C.layout.board w δ).gates y) t 0 false C.output
  have hz : z ≤ 1 := (read_le _).2
  have hd : 0 < (δ:ℝ) := h.valid.delta.1
  have hw : 0 < (w:ℝ) := h.valid.lam
  have hh := h.primary hc ht hp he
  change y t = (δ:ℝ) - _ * _ + (w:ℝ)/4 * z + _ at hh
  rw [h.reading]
  have hb := nonneg (C.layout.board w δ) ht (j := 0) (by rw [slot_zero];exact shrink he)
  refine le_min (by linarith [hu.2]) (le_max_of_le_left ?_)
  linarith [mul_nonneg hd.le hu.1,mul_le_of_le_one_right hw.le hz]

variable (hw : Tuned C.layout w κ δ)
include hw

theorem first (hp : Single C.n v y t) (he : t ≡ 0 [MOD period C.n])
    (hl : t ≤ edge C.n) (hs : date C.n ≤ t + blockLen C.n) : ramp C.n t ≤ v t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t (date C.n) with ht|ht
    · rw [h.initial t ht,full,ite_eq_left he]
      exact ramp_le hs
    have hu := ramp_mean (v := v) ((before _).trans ht.le) fun s hs =>
      ih s hs.lt (hp.prior hs.lt.le) (hs.same.trans he) (hs.lt.le.trans hl) (ht.le.trans hs.near)
    have hh := h.lower hc ht hp he
    have hb : t ≡ slot (0 : Label C.n) [MOD half C.n] := by rw [slot_zero];exact shrink he
    rw [extra _ ht hl hb] at hh
    linarith [hw.tiny,hw.room.rate']

theorem second (hp : Single C.n v y t) (he : t ≡ 0 [MOD period C.n]) :
    fall C.n w t ≤ v t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t (edge C.n) with hl|hl
    · rw [fall_before w hl]
      rcases le_or_gt t (date C.n) with ht|ht
      · rw [h.initial t ht,full,ite_eq_left he];norm_num
      exact (ramp_ge hl).trans (h.first hc hw hp he hl (ht.le.trans (Nat.le_add_right ..)))
    have ht : date C.n < t := by unfold edge at hl;omega
    have hu : fall C.n w t + (w:ℝ) ≤ mean C.n v t :=
      le_mean ((before _).trans ht.le) fun s hs =>
        (fall_step hw.room.real hl hs.lt).trans (ih s hs.lt (hp.prior hs.lt.le) (hs.same.trans he))
    have hh := h.lower hc ht hp he
    rw [late _ hl] at hh
    linarith [hw.room.rate',hw.room.real]

theorem warm (hp : Single C.n v y t) (ht : t ≤ date C.n+1+margin C.n (count C.n)) :
    Warm C.n v t := by
  intro s hs he
  exact (hw.fall_small (hs.le.trans ht)).trans (h.second hc hw (hp.prior hs.le) he)

theorem all_points (t : ℕ) : Point C.n v y t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t (date C.n) with ht|ht
    · refine ⟨fun hn => of_not_not fun he => hn ?_,h.old_slots t ht⟩
      rw [h.initial t ht,full,ite_eq_right he]
    have hp : Single C.n v y t :=
      ⟨fun s hs => (ih s hs).1,fun s hs => (ih s hs).2⟩
    rcases le_total t (date C.n+1+margin C.n (count C.n)) with hl|hl
    · exact h.early hw.room.budget ht hp (h.warm hc hw hp hl)
    exact h.regular hw.stable hl hp

theorem single (t : ℕ) : Single C.n v y t :=
  ⟨fun s _ => (h.all_points hc hw s).1,fun s _ => (h.all_points hc hw s).2⟩

end Trial
end Competing.Calendar.Kick
