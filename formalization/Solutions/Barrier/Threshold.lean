module
public import Solutions.Barrier.Exponent

/-! The strict threshold at exponential intervention frequencies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing.Candidate
variable {d : ℕ} {C : Construction d} {q : ℝ} {B : Sizes}

theorem exponentLaw.limit (h : exponentLaw C) (hc : ContinuousOn C.B₀ C.I.closed)
    (hq : q ∈ C.I.closed) (hb : along B q) (hi : ∀ᶠ n in atTop, (B n).alpha ∈ C.I.closed)
    (ι : Starts d) :
    (∀ᶠ n in atTop, 0 < C.dB (B n) (ι (B n))) ∧
    Tendsto (fun n => Arm.negLog (B n) (C.dB (B n) (ι (B n)))) atTop (𝓝 (C.B₀ q)) := by
  obtain ⟨_,hh⟩ := h
  have ht := (hc q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hb.2 hi)
  constructor
  · obtain ⟨N,_,hN⟩ := hh 1 one_pos
    filter_upwards [hi,hb.1.eventually (eventually_ge_atTop N)] with n hn hn'
    exact ((hN _ hn' hn).2.2 _).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨e,h0,h1⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨N,_,hN⟩ := hh e (by exact_mod_cast h0)
  filter_upwards [hi,hb.1.eventually (eventually_ge_atTop N),
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with n hn hn' he
  refine (dist_triangle _ (C.B₀ (B n).alpha) _).trans_lt ?_
  have hu : dist (Arm.negLog (B n) (C.dB (B n) (ι (B n)))) (C.B₀ (B n).alpha) ≤ e := by
    rw [Real.dist_eq]
    exact ((hN _ hn' hn).2.2 _).2
  exact (add_lt_add (hu.trans_lt h1) he).trans_eq (add_halves _)

theorem transfer.frequency_control (h : transfer C) (hr : recovery C) (hl : localStructure C)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    uniformLarge C.I.closed fun b => ∀ ι,
      let δ := b.decay a
      let G := C.D.gap b ι
      let S := C.scale b ι
      let D := C.dB b ι
      let F := C.D.frontier b ι δ
      0 < G ∧ 0 < S ∧ G/2 ≤ D*S ∧ D*S ≤ 3*G/2 ∧
        |F/G - C.target b ι δ/G| ≤ ε := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,hp⟩,hf,_,ht,_⟩ := hr
  obtain ⟨_,_,hg⟩ := h.uniform_gap
  obtain ⟨N,hN⟩ := (hg.inter hp).inter ((hf ε hε).inter (ht.2 (1/2) (by norm_num)))
  refine ⟨N,fun b hn hq ι => ?_⟩
  obtain ⟨⟨hv,_,_,_,hs⟩,h1,h2⟩ := hN b hn (C.J.inside_closed (hl.2.1 hq))
  have hgp := (hv ι).2.2.1
  have hsp := hs ι
  obtain ⟨hu,hw⟩ := (h2 ι).half
  have hd : b.decay a ≤ 1 := (b.decay_anti.antitone ha.le).trans_eq b.decay_zero
  have he := h1 ι _ ⟨(b.decay_pos a).le,hd⟩
  refine ⟨hgp,hsp,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hu hsp.le,
      div_mul_cancel₀ (C.D.gap b ι) hsp.ne']
  · linarith [mul_le_mul_of_nonneg_right hw hsp.le,
      div_mul_cancel₀ (C.D.gap b ι) hsp.ne']
  rw [← sub_div,abs_div,abs_of_pos hgp]
  exact (div_le_iff₀ hgp).mpr (he.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hε.le))

theorem transfer.threshold (h : transfer C) (hr : recovery C) (hl : localStructure C)
    (hc : ContinuousOn C.B₀ C.I.closed) (he : exponentLaw C) : frequencyThreshold C := by
  intro q hq B hb hi ι a ha
  obtain ⟨hd,ht⟩ := he.limit hc hq hb hi ι
  have heq (b : Budget) : exp (-a*b.N) = b.decay a := by
    rw [Budget.decay,neg_mul,mul_comm a,neg_mul]
  constructor
  · intro hlt
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨c,hc,hc'⟩ := exists_between hlt
    filter_upwards [hd,ht.eventually (lt_mem_nhds hc'),
      (hb.decay (sub_pos.mpr hc)).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      (h.frequency_control hr hl (half_pos hε) ha).along hb hi] with n hn hh hs hf
    obtain ⟨hg,hS,h1,h2,h3⟩ := hf (ι (B n))
    have h4 : C.dB (B n) (ι (B n)) ≤ (B n).decay a * (1/2) := by
      rw [← Arm.decay_log hn (B n)]
      have hv := (B n).decay_anti.antitone hh.le
      rw [show c = a+(c-a) by ring,Budget.decay_add] at hv
      exact hv.trans (mul_le_mul_of_nonneg_left hs.le ((B n).decay_pos _).le)
    have he : C.target (B n) (ι (B n)) ((B n).decay a) = C.D.gap (B n) (ι (B n)) :=
      min_eq_left (by linarith [mul_le_mul_of_nonneg_right h4 hS.le])
    rw [he,div_self hg.ne'] at h3
    rw [heq,Real.dist_eq]
    exact h3.trans_lt (half_lt_self hε)
  intro hlt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  filter_upwards [hd,ht.eventually (gt_mem_nhds hc),
    (hb.decay (sub_pos.mpr hc')).eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity)),
    (h.frequency_control hr hl (half_pos hε) ha).along hb hi] with n hn hh hs hf
  obtain ⟨hg,hS,h1,h2,h3⟩ := hf (ι (B n))
  have h4 : (B n).decay a ≤ ε/4 * C.dB (B n) (ι (B n)) := by
    rw [← Arm.decay_log hn (B n),show a = a-c+c by ring,Budget.decay_add]
    exact mul_le_mul hs.le ((B n).decay_anti.antitone hh.le) ((B n).decay_pos _).le
      (by positivity)
  have hu : C.target (B n) (ι (B n)) ((B n).decay a) / C.D.gap (B n) (ι (B n)) ≤ 3*ε/8 := by
    apply (div_le_iff₀ hg).mpr
    refine (min_le_right ..).trans ?_
    linarith [mul_le_mul_of_nonneg_right h4 hS.le,mul_le_mul_of_nonneg_left h2 hε.le]
  have hz := div_nonneg (le_min hg.le (mul_nonneg ((B n).decay_pos a).le hS.le)) hg.le
  rw [heq,Real.dist_eq,sub_zero]
  change 0 ≤ C.target (B n) (ι (B n)) ((B n).decay a) / C.D.gap (B n) (ι (B n)) at hz
  exact abs_lt.mpr (by constructor <;> linarith [abs_le.mp h3])

end Competing.Candidate
