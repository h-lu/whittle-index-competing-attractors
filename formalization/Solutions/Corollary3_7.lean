module
public import Solutions.Selection.Exclusion

/-! The actual gap lies asymptotically between the smallest and largest
loss on a minimizing orbit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace Competing

theorem finite_greatest {s : Set ℝ} (hs : s.Finite) (hn : s.Nonempty) :
    IsGreatest s (sSup s) := by
  obtain ⟨x,hx,hm⟩ := exists_max_image hs.toFinset id (hs.toFinset_nonempty.mpr hn)
  have h : IsGreatest s x := ⟨hs.mem_toFinset.mp hx,fun _ h => hm _ (hs.mem_toFinset.mpr h)⟩
  rwa [h.csSup_eq]

theorem limit_sandwich {G : ℕ → ℝ} {a b : ℝ}
    (hl : ∀ c < a, ∀ᶠ n in atTop, c < G n)
    (hu : ∀ c > b, ∀ᶠ n in atTop, G n < c) :
    a ≤ liminf G atTop ∧ liminf G atTop ≤ limsup G atTop ∧ limsup G atTop ≤ b ∧
    (a = 0 → b = 0 → Tendsto G atTop (𝓝 0)) := by
  have h1 := isBoundedUnder_of_eventually_ge
    ((hl (a-1) (by linarith)).mono fun _ h => h.le)
  have h2 := isBoundedUnder_of_eventually_le
    ((hu (b+1) (by linarith)).mono fun _ h => h.le)
  exact ⟨le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le h2.isCoboundedUnder_ge ((hl c hc).mono fun _ h => h.le),
    liminf_le_limsup h2 h1,le_of_forall_gt_imp_ge_of_dense fun c hc =>
      limsup_le_of_le h1.isCoboundedUnder_le ((hu c hc).mono fun _ h => h.le),
    fun h h' => tendsto_order.mpr ⟨h ▸ hl,h' ▸ hu⟩⟩

variable {d : ℕ} {A : RationalArm d} {D : Arm d} {q : ℝ} {B : Sizes} {p : V d}

theorem Arm.loss_extrema (h : D.finiteChain q) (hD : D.Stochastic) (hp : D.Fixed q p) :
    IsLeast (D.minLosses q) (sInf (D.minLosses q)) ∧
    IsGreatest (D.minLosses q) (sSup (D.minLosses q)) := by
  obtain ⟨E,hE⟩ := minimizing_exists h hD ⟨_,hp.orbit⟩
  have hf : (D.minLosses q).Finite := by
    refine ((h.orbits hD).image (D.orbitLoss q)).subset ?_
    rintro y ⟨F,hF,rfl⟩
    exact ⟨F,hF.1,rfl⟩
  have hn : (D.minLosses q).Nonempty := ⟨_,E,hE,rfl⟩
  exact ⟨finite_least hf hn,finite_greatest hf hn⟩

theorem Arm.sole.zero (hs : D.sole q p) (h : D.finiteChain q)
    (hD : D.Standard) (hp : D.Fixed q p) {v} (hv : v ∈ D.minLosses q) : v = 0 := by
  obtain ⟨E,hE,rfl⟩ := hv
  rw [hs.only hp h hD.1 hE]
  simp [orbitLoss,hp.reward hD]

theorem RationalArm.good.beaten_pos (h : A.good) (hq : inDomain A.real q)
    (hp : A.real.Fixed q p) (hb : A.real.beaten q p) {v} (hv : v ∈ A.real.minLosses q) : 0 < v := by
  obtain ⟨E,hE,rfl⟩ := hv
  refine h.orbit_loss hq.inside (hq.finite.periodic h.1) hE.1 ?_
  rw [← (h.fixed_iff hq.inside p).mp hp]
  intro he
  have hh := (Arm.beaten.iff hp hq.finite h.1).mp hb
  rw [← he,hE.2] at hh
  exact lt_irrefl _ hh

theorem Solution.proves_corollary3_7 : Candidate.corollary3_7 := by
  refine ⟨proves_strictCertificates,fun d A h q hq p hp B hB ι => ?_⟩
  let D := A.real
  let G := fun n => D.gap (B n) (ι n)
  obtain ⟨hl,hu⟩ := Arm.loss_extrema hq.finite h.1 hp
  obtain ⟨m,hm,hf⟩ := hq.finite.smooth h.1
  let f := D.smoothLoss q m
  have hc : Continuous f := D.smooth_continuous q m
  have h0 (x) (hx : simplex x) (he : D.rate q x = 0) : f x ∈ D.minLosses q := by
    obtain ⟨E,hE,hy⟩ := (Arm.rate_zero hq.finite h.1 h.pos hx).mp he
    exact ⟨_,hE,hf E hE.1 x hy⟩
  have ht : Tendsto (fun n => G n - D.mean (ι n) f) atTop (𝓝 0) :=
    Arm.smooth_mean h.1 hB ι h.standard.2.1 (Set.Ioo_subset_Icc_self hq.inside) hm
  have hg (c) (h' : c < sInf (D.minLosses q)) : ∀ᶠ n in atTop, c < G n := by
    obtain ⟨v,hv,hv'⟩ := exists_between h'
    have hs := h.mean_upper hq hB ι (c := -v) hc.neg fun x hx he =>
      neg_lt_neg (hv'.trans_le (hl.2 (h0 x hx he)))
    filter_upwards [hs,ht.eventually (lt_mem_nhds (sub_neg.mpr hv))] with n hn he
    have hneg : D.mean (ι n) (-f) = -D.mean (ι n) f := by
      simp only [Arm.mean,Pi.neg_apply,mul_neg,sum_neg_distrib]
    rw [hneg] at hn
    linarith
  have hk (c) (h' : sSup (D.minLosses q) < c) : ∀ᶠ n in atTop, G n < c := by
    obtain ⟨v,hv,hv'⟩ := exists_between h'
    have hs := h.mean_upper hq hB ι hc fun x hx he => (hu.2 (h0 x hx he)).trans_lt hv
    filter_upwards [hs,ht.eventually (gt_mem_nhds (sub_pos.mpr hv'))] with n hn he
    linarith
  obtain ⟨h1,h2,h3,h4⟩ := limit_sandwich hg hk
  exact ⟨hl,hu,h1,h2,h3,fun hs => h4 (hs.zero hq.finite h.standard hp hl.1)
    (hs.zero hq.finite h.standard hp hu.1),fun hb => (h.beaten_pos hq hp hb hl.1).trans_le h1⟩

end Competing
