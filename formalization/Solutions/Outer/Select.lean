module
public import Solutions.Outer.Interval

/-! The two radii can be chosen in order with arbitrarily small
rational upper bounds. A tail of dyadic scales then works without
changing any earlier parameter. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Competing.Memory
namespace Competing.Calendar

theorem rational_below {P : ℚ → Prop}
    (hp : ∀ᶠ r : ℝ in 𝓝 0, ∀ a : ℚ, 0 < a → (a:ℝ) ≤ r → P a)
    {b : ℚ} (hb : 0 < b) : ∃ a : ℚ, 0 < a ∧ a < b ∧ P a := by
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨a,ha,hu⟩ := exists_rat_btwn (lt_min hr (Rat.cast_pos.mpr hb))
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hu
  have ha' : 0 < a := Rat.cast_pos.mp ha
  exact ⟨a,ha',Rat.cast_lt.mp ht,hv (y := a)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos ha];exact hs) _ ha' le_rfl⟩

def setup {n : ℕ} (w ε : ℚ) (c : Values n) (u e : ℚ) (h : ℕ) (I : Segment) (S : QCov) :
    SetUp n := ⟨band w ε h,I,c,u,e,period n,land,S⟩

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
    {a : X} {w δ ε κ u e : ℚ} {θ : Trim C.n} {c : Values C.n}
namespace Setting
variable (h : C.Setting on) (hw : Kick.Tuned C.layout w κ δ)
    (ha : C.Alarm a) (hb : (C.layout.board w δ).Built ε θ)
include h hw hb

theorem scales (hc : realVec c = C.centerPt on w δ ε θ)
    (hu : C.Radius on w δ ε θ u) (he : C.Steering on w δ ε θ u e) :
    ∀ᶠ i : ℕ in atTop, w/2^i < δ/20 ∧
      ∀ I S, C.Control on w δ ε θ (setup w ε c u e i I S) := by
  have he' : 0 < (e:ℝ) := Rat.cast_pos.mpr he.1
  have ht := tendsto_tv_self ((C.trace_cont on w δ ε θ (pulse C.n)).tendsto (1/2))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (_root_.half_pos he')))
  have hp := hb.slow.pos
  filter_upwards [small_band hw.width hp hw.delta,(distance_zero w ε).eventually
    (gt_mem_nhds (lt_min hr he'))] with i hi hd
  obtain ⟨h1,h2,h3⟩ := hi
  have hv (q) (hq : q ∈ (band w ε i).closed) : |q-1/2| < min r (e:ℝ) :=
    (band_inside hw.width hp hq).2.trans hd
  have hh (q) (hq : q ∈ (band w ε i).closed) :
      tv (C.trace on w δ ε θ q (pulse C.n)) (realVec c) ≤ (e:ℝ)/2 := by
    rw [hc]
    exact le_of_lt (hs (y := q) (by rw [Real.dist_eq];exact (lt_min_iff.mp (hv q hq)).1))
  refine ⟨h2,fun I S =>
    ⟨⟨h,hw.room,hb,hu,rfl,rfl,h1,h3,hc,?_⟩,he,fun q hq => (lt_min_iff.mp (hv q hq)).2.le,hh⟩⟩
  have hle : 2*(e:ℝ) < u := by exact_mod_cast he.2.1
  exact fun q hq => (hh q hq).trans (show (e:ℝ)/2 ≤ u by linarith)

include ha

theorem select {b f : ℚ} (hb' : 0 < b) (hf : 0 < f) :
    ∃ (c : Values C.n) (u e : ℚ), 0 < u ∧ u < b ∧ 0 < e ∧ e < f ∧
      ∀ᶠ i : ℕ in atTop, w/2^i < δ/20 ∧
        ∀ I S, C.Control on w δ ε θ (setup w ε c u e i I S) := by
  obtain ⟨u,hu,hu',h₁⟩ := rational_below (h.radius hw.room hb) hb'
  obtain ⟨c,hc⟩ := h.rational hw.room hb h₁
  obtain ⟨e,he,he',h₂⟩ := rational_below (h.steer hw ha hb hu) hf
  exact ⟨c,u,e,hu,hu',he,he',h.scales hw hb hc h₁ h₂⟩

end Setting
end Circuit
end Competing.Calendar
