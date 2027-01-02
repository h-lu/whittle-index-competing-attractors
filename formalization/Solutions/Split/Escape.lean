module
public import Solutions.Split.Core

/-! A minimizing singleton cannot have a zero-action exit. A single
uniform passage calculation controls exits on an exponential horizon. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {B : Sizes} {q r : ℝ} {p : V d}

theorem Arm.minimizing.isolated (hm : D.minimizing q {p}) (h : D.finiteChain q)
    (hD : D.Stochastic) (hP : D.positive) {y} (hy : simplex y)
    (he : D.passage q p y = 0) : y = p := by
  have hx := mem_singleton_self p
  have hs := hm.1.simplex hD hx
  obtain ⟨F,hF,hv⟩ := (h.min_zero hD hP hy).1
  obtain ⟨z,hz⟩ := hF.nonempty
  have hs' := hF.simplex hD hz
  rw [hF.to_eq hD hP hy hz] at hv
  have h2 : D.between q {p} F = 0 := by
    rw [hm.1.between_eq hF hD hP hx hz]
    exact le_antisymm (by linarith [passage_triangle hD hP q hs hy hs']) (passage_nonneg hD hP ..)
  have h3 := hm.reverse h hD hP hF h2
  rw [hF.between_eq hm.1 hD hP hz hx] at h3
  exact mem_singleton.mp (hm.1.same h hD hP hx hy he (le_antisymm
    (by linarith [passage_triangle hD hP q hy hs' hs]) (passage_nonneg hD hP ..)))

theorem Arm.minimizing.escape (hm : D.minimizing q {p}) (hD : D.Stochastic)
    (hP : D.positive) (hq : inDomain D q) (hr : 0 < r) :
    ∃ e : ℝ, 0 < e ∧ ∀ y, simplex y → r ≤ tv y p → e ≤ D.passage q p y := by
  obtain ⟨R,hR,hq'⟩ := hq
  have hc : ContinuousOn (D.passage q p) {x | simplex x} :=
    (passage_continuous hD hP hR).comp (f := fun y => (q,p,y))
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun _ hy => ⟨hq',hm.1.simplex hD (mem_singleton_self _),hy⟩)
  have hk := (simplex_compact d).inter_right
    (isClosed_le (continuous_const (y := r)) (show Continuous (fun x => tv x p) by unfold tv; fun_prop))
  by_cases hn : ({x | simplex x} ∩ {x | r ≤ tv x p}).Nonempty
  · obtain ⟨y,⟨hy,ht⟩,hl⟩ := hk.exists_isMinOn hn (hc.mono Set.inter_subset_left)
    have he : 0 < D.passage q p y := by
      refine lt_of_le_of_ne (passage_nonneg hD hP ..) ?_
      intro hg
      have hv := hm.isolated (hR.finite hq') hD hP hy hg.symm
      exact hr.not_ge ((show r ≤ tv y p from ht).trans_eq (by rw [hv,tv_self]))
    exact ⟨_,he,fun _ hx hh => hl ⟨hx,hh⟩⟩
  exact ⟨1,one_pos,fun x hx ht => (hn ⟨x,hx,ht⟩).elim⟩

theorem Arm.minimizing.tube (hm : D.minimizing q {p}) (hD : D.Stochastic)
    (hP : D.positive) (hq : inDomain D q) (hr : 0 < r) (hB : along B q) :
    ∃ a γ e : ℝ, 0 < a ∧ a ≤ r ∧ 0 < γ ∧ 0 < e ∧ ∀ᶠ n in atTop,
      ∀ x y : Cell d (B n), tv (Cell.pt x) p < a → r ≤ tv (Cell.pt y) p →
        (wChain hD (B n)).hit y (horizon (B n) γ) x ≤ (B n).decay e := by
  obtain ⟨c,hc,hv⟩ := hm.escape hD hP hq hr
  obtain ⟨R,hR,hq'⟩ := hq
  obtain ⟨w,hw⟩ := Alg.PassPack.complete hR hD (div_pos hc (by norm_num : (0:ℝ) < 4))
  have hd : 0 < (w.δ:ℝ) := hw.2.2.2.2.1.2.1
  refine ⟨min r (w.δ:ℝ),w.γ,c/2,lt_min hr hd,min_le_left ..,
    Rat.cast_pos.mpr hw.γpos,half_pos hc,?_⟩
  filter_upwards [hB.1.eventually (eventually_ge_atTop w.N),
    Metric.tendsto_nhds.mp hB.2 _ hd] with n hn hα
  rw [Real.dist_eq] at hα
  intro x y hx hy
  have hx' := (lt_min_iff.mp hx).2
  have he := hw.modulus hD hP hR hq' hq' x.simplex y.simplex
    (hm.1.simplex hD (mem_singleton_self _)) y.simplex (by simpa [changeSize] using hx'.le)
  refine (hw.sandwich hD hP hR hq' hn hα x y).2.trans ((B n).decay_anti.antitone ?_)
  unfold gridCost
  linarith [abs_le.mp he,hv _ y.simplex hy]

end Competing
