module
public import Solutions.Kick.Fire

/-! Persistent high activation would force a uniform decrease on
every marker, a contradiction. Once the first low value occurs
the previous sample block is small enough for irreversible drift. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar.Kick
variable {X : Type} [Fintype X] {C : Circuit X} {w κ δ : ℚ}
  {v y : ℕ → ℝ} {a : X} {t s : ℕ}

namespace Trial
variable (h : Trial (C.layout.board w δ) v y) (hw : Tuned C.layout w κ δ)
    (ha : C.Alarm a)
include h hw ha

theorem drain (hh : High C.n v) (ht : edge C.n < t) (he : t ≡ 0 [MOD period C.n]) :
    v t + (w:ℝ)/10 ≤ mean C.n v t := by
  have ht' : date C.n < t := by unfold edge at ht;omega
  have he' : t ≡ slot (0 : Label C.n) [MOD period C.n] := by rw [slot_zero];exact he
  obtain ⟨h1,h2,h3⟩ := ordinary_back ht he' C.output
  have hf : takeAt ((C.layout.board w δ).gates y) t 0 false C.output = 1 :=
    h.fire hw hh ha h1 h3 (Or.inr C.output_group)
  have hc := h.primary ha.valid ht' (h.single ha.valid hw t) he
  dsimp only at hc
  rw [hf,late _ ht] at hc
  have hl := hh t he
  have hb := (h.track t).active (t := t) (by omega) le_rfl (by linarith)
  have hm := (mean_unit (v := v) ((before C.n).trans ht'.le) fun _ _ => h.unit _).2
  linarith [hw.room.rate',hw.room.real,mul_le_of_le_one_right hw.room.lower.le hm]

theorem low : ∃ s, s ≡ 0 [MOD period C.n] ∧ v s ≤ 35/100 := by
  by_contra! hh
  have hd : 0 < (w:ℝ)/10 := div_pos hw.room.real (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / ((w:ℝ)/10))
  let u := edge C.n + 1 + m * blockLen C.n
  let t := u * period C.n
  have ht : t ≡ 0 [MOD period C.n] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
  have hu : u ≤ t := Nat.le_mul_of_pos_right _ (length_pos _)
  have hv : v t ≤ 0 := by
    refine extinct hd ((div_lt_iff₀ hd).mp hm) (a := edge C.n + 1) hu
      (fun s _ _ => (h.unit _).2) ?_
    intro s hs _ he _
    have hl : span C.n ≤ s := by unfold edge at hs;omega
    obtain ⟨j,hj,hv⟩ := mean_max hl v
    exact ⟨_,hj,(h.drain hw ha hh hs (he.trans ht)).trans hv⟩
  linarith [hh t ht]

theorem crossed : ∃ s, date C.n + 1 + margin C.n (count C.n) ≤ s ∧ s ≡ 0 [MOD period C.n] ∧
    ∀ t, t ≤ s → s ≤ t + span C.n → t ≡ s [MOD period C.n] → v t ≤ 4/10 := by
  obtain ⟨s,he,hv⟩ := h.low hw ha
  have hs : date C.n + 1 + margin C.n (count C.n) ≤ s := by
    by_contra! hl
    linarith [h.warm ha.valid hw (h.single ha.valid hw (s+1)) hl s (by omega) he]
  refine ⟨s,hs,he,fun t ht hu ht' => ?_⟩
  have hh := h.track s
  by_cases hp : (precision C.n:ℝ) ≤ v t
  · have ha' := hh.nearby hw.stable (by unfold margin at hs;omega) ht hp
      (t := s) (by omega) (by omega) le_rfl ht'.symm
    linarith [(abs_le.mp ha').1]
  linarith [hh.threshold hw.stable]

omit ha in
theorem small_block (hs : date C.n+1+margin C.n (count C.n) ≤ s)
    (hu : ∀ r, r ≤ s → s ≤ r + span C.n → r ≡ s [MOD period C.n] → v r ≤ 4/10)
    (ht : s ≤ t) (he : t ≡ s [MOD period C.n]) :
    mean C.n v t ≤ 4/10 ∧ v t ≤ 4/10 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have h0 : date C.n + 1 + span C.n ≤ t := by unfold margin at hs;omega
    have hm : mean C.n v t ≤ 4/10 := by
      refine mean_le (by omega) fun r hr => ?_
      have hr' := hr.same.trans he
      rcases le_total r s with hl|hl
      · exact hu _ hl (ht.trans hr.near') hr'
      exact (ih r hr.lt hl hr').2
    refine ⟨hm,?_⟩
    rcases le_or_gt (v t) 0 with hz|hz
    · linarith
    have hh := h.track t
    have hd := (hh.delay t h0 le_rfl).trans
      (show 0 ≤ (((C.layout.board w δ).δ:ℝ)/40) by linarith [h.valid.delta.1])
    linarith [hh.descent hw.stable h.safe (hs.trans ht) le_rfl hz hd hm,h.valid.delta.1]

end Trial
end Competing.Calendar.Kick
