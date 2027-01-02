module
public import Solutions.Recovery.Trigger

/-! Relative estimates with a common threshold for all frequencies,
including arbitrarily small positive allowances. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {ι : Initial d b}
  {h : Bias d} {δ ε e : ℝ}

theorem relative.frontier {S G D R F : ℝ} (h : relative e D (G/S))
    (hS : 0 < S) (hG : 0 < G) (hδ : 0 ≤ δ) (he : e ∈ Set.Icc (0:ℝ) 1) (hε : 2*e ≤ ε)
    (h1 : min δ D * ((1-e)*S) ≤ R) (h2 : R ≤ F) (h3 : F ≤ G)
    (h4 : F ≤ δ * ((1+e)*S)) :
    relative ε F (min G (δ*S)) ∧ relative ε R (min G (δ*S)) := by
  let t := min G (δ*S)
  have ht : 0 ≤ t := le_min hG.le (mul_nonneg hδ hS.le)
  have hb : (1-e)*G ≤ D*S := by
    have hl := mul_le_mul_of_nonneg_right (abs_le.mp h).1 hS.le
    rw [sub_mul,div_mul_cancel₀ _ hS.ne',neg_mul,mul_assoc,div_mul_cancel₀ _ hS.ne'] at hl
    linarith
  have hv : (1-e)*t ≤ min δ D * S := by
    rw [min_mul_of_nonneg _ _ hS.le]
    exact le_min ((mul_le_of_le_one_left ht (by linarith [he.1])).trans (min_le_right ..))
      ((mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr he.2)).trans hb)
  have hl : t - ε*t ≤ R := by
    linarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr he.2),
      mul_nonneg (sq_nonneg e) ht,mul_le_mul_of_nonneg_right hε ht]
  have hu : F ≤ t + ε*t := by
    rcases le_total G (δ*S) with hd|hd
    · exact h3.trans (by rw [show t = G from min_eq_left hd]
                         exact le_add_of_nonneg_right (mul_nonneg (by linarith [he.1]) hG.le))
    rw [show t = δ*S from min_eq_right hd]
    linarith [mul_le_mul_of_nonneg_right (by linarith [he.1] : e ≤ ε) (mul_nonneg hδ hS.le)]
  change relative ε F t ∧ relative ε R t
  exact ⟨abs_le.mpr (by constructor <;> linarith),abs_le.mpr (by constructor <;> linarith)⟩

theorem Construction.poisson.prefix_lower (hh : C.poisson ι h) (ha : C.arm.good) (hp : prices C)
    (hδ : 0 ≤ δ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ (p : Past d b) x, ∀ a ∈ (C.triggered p x).support, intervention x a →
      c ≤ C.advantage ι h (counts x) (activeCounts x a)) :
    min δ (C.dB b ι) * c ≤ C.D.upper (C.limited δ) ι - C.D.wValue b ι := by
  rw [dB,C.triggered_eq,C.limited_eq]
  refine (mul_le_mul_of_nonneg_right (ration.lower ha.1 ha.pos hδ _ ι) hc).trans
    (hh.gain_lower ha hp hc _ ?_)
  intro p x a hs hi
  refine hv p x a ?_ hi
  rw [C.triggered_eq,Support.deterministic,PMF.support_pure,Set.mem_singleton_iff]
  exact ration.used hs hi

theorem Candidate.triggerLaw.uniform (hb : triggerLaw C) (ht : transfer C)
    (hp : prices C) (hpulse : pulse C) (hr : returnGrowth C)
    (hs : biasEnds C) (hd : dropOnTrigger C) (hε : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ ι, ∀ δ : ℝ, 0 ≤ δ →
      relative ε (C.D.frontier b ι δ) (C.target b ι δ) ∧
      relative ε (C.D.upper (C.limited δ) ι - C.D.wValue b ι) (C.target b ι δ) := by
  let e := min 1 (ε/2)
  have he : 0 < e := lt_min one_pos (half_pos hε)
  have h1 : e ≤ 1 := min_le_left ..
  have he' : 2*e ≤ ε := by linarith [show e ≤ ε/2 from min_le_right ..]
  obtain ⟨_,_,hu⟩ := ht.uniform_gap
  have ⟨_,_,_,_,hg⟩ := hr
  filter_upwards [hu.eventually,hg.eventually,(hb.2 e he).eventually,
    ht.line_upper hr hs he,hpulse.line_lower hd he] with b hu hg hv hl hw
  intro ι δ hδ
  obtain ⟨h,hh,_⟩ := Construction.poisson_exists ht.1.1 hp ι
  have hS := hg.2.2.2 ι
  have hG := (hu ι).2.2.1
  exact (hv ι).frontier hS hG hδ ⟨he.le,h1⟩ he'
    (hh.prefix_lower ht.1.1 hp hδ (mul_nonneg (sub_nonneg.mpr h1) hS.le) (hw ι h hh))
    (Arm.gain_le ht.1.1.1 ((Construction.prefix_bound ht.1.1 b hδ).2 ι))
    (Arm.frontier_cap ht.1.1.1 ι hδ).2
    (hh.frontier_upper ht.1.1 hp (mul_nonneg (by linarith) hS.le) (hl ι h hh) hδ)

theorem Candidate.transfer.recover (ht : transfer C) (hp : prices C) (hr : regions C)
    (hpulse : pulse C) (hg : returnGrowth C) (hs : biasEnds C) (hd : dropOnTrigger C)
    (hb : fastTrigger C) : recovery C ∧ recoveryLemmas C := by
  have ht' := hb.frequency ht hp hpulse hg hs hd
  have h := fun {ε} (he : 0 < ε) => ht'.uniform ht hp hpulse hg hs hd he
  refine ⟨⟨hp,hr,hpulse,hpulse.dates ht.1.1,hg,?_,hp.endpoints ht.1.1,ht',
    ⟨fun b _ _ hδ => Construction.prefix_bound ht.1.1 b hδ.1.le,?_⟩⟩,
    hp.performance ht.1.1,hs,hd,hp.slope ht.1.1⟩
  · exact fun ε he => uniformLarge_iff.mpr ((h he).mono fun _ hv ι δ hδ => (hv ι δ hδ.1).1)
  exact fun ε he => uniformLarge_iff.mpr ((h he).mono fun _ hv ι δ hδ => (hv ι δ hδ.1.le).2)

end Competing
