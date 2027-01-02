module
public import Solutions.Spectrum.Stages

/-! Continuous profile images, and stability of both limiting endpoints
under approximation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem acc_close {u v : ℕ → ℝ}
    (h : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) : acc u = acc v := by
  have rev : Tendsto (fun n => dist (v n) (u n)) atTop (𝓝 0) :=
    h.congr (fun _ => dist_comm _ _)
  exact Set.Subset.antisymm
    (fun _ ⟨k,hk,ht⟩ => ⟨k,hk,ht.congr_dist (h.comp hk.tendsto_atTop)⟩)
    (fun _ ⟨k,hk,ht⟩ => ⟨k,hk,ht.congr_dist (rev.comp hk.tendsto_atTop)⟩)

namespace Spectrum

def unit : Set ℝ := Set.Icc 0 1
def U : Segment := ⟨0,1⟩
@[simp] theorem closed_U : U.closed = unit := by simp [U,unit,Segment.closed]

def values (a : ℕ → ℚ) (n : ℕ) : ℝ := a n
def hull (u : ℕ → ℝ) := Set.Icc (liminf u atTop) (limsup u atTop)

def Within (u : ℕ → ℝ) := ∀ n, u n ∈ unit

variable {u v : ℕ → ℝ} {a : ℕ → ℚ} {f : ℝ → ℝ}

theorem within_values (ha : unitSequence a) : Within (values a) :=
  fun n => ⟨by unfold values;exact_mod_cast (ha n).1,
    by unfold values;exact_mod_cast (ha n).2⟩

namespace Within
theorem bounds (hu : Within u) :
    IsBoundedUnder (· ≥ ·) atTop u ∧ IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨isBoundedUnder_of_eventually_ge (.of_forall fun n => (hu n).1),
    isBoundedUnder_of_eventually_le (.of_forall fun n => (hu n).2)⟩

theorem member (hu : Within u) : acc u ⊆ unit := by
  rintro x ⟨k,hk,h⟩
  exact isClosed_Icc.mem_of_tendsto h (.of_forall fun n => hu (k n))

theorem endpoints (hu : Within u) :
    liminf u atTop ∈ acc u ∧ limsup u atTop ∈ acc u := by
  obtain ⟨hl,hg⟩ := hu.bounds
  exact ⟨mem_acc_iff.mpr (MapClusterPt.liminf hg.isCoboundedUnder_ge hl),
    mem_acc_iff.mpr (MapClusterPt.limsup hl.isCoboundedUnder_le hg)⟩

theorem cover (hu : Within u) : acc u ⊆ hull u :=
  fun _ hx => ⟨(mem_acc_iff.mp hx).liminf_le hu.bounds.1,
    (mem_acc_iff.mp hx).le_limsup hu.bounds.2⟩

theorem closed (hu : Within u) : hull u ⊆ unit :=
  Set.Icc_subset_Icc (hu.member hu.endpoints.1).1 (hu.member hu.endpoints.2).2

theorem hull_eq (hu : Within u) (hv : Within v) (he : acc u = acc v) : hull u = hull v := by
  have h (x) := Set.ext_iff.mp he x
  exact Set.Subset.antisymm
    (Set.Icc_subset_Icc (hv.cover ((h _).mp hu.endpoints.1)).1
      (hv.cover ((h _).mp hu.endpoints.2)).2)
    (Set.Icc_subset_Icc (hu.cover ((h _).mpr hv.endpoints.1)).1
      (hu.cover ((h _).mpr hv.endpoints.2)).2)

theorem map (hu : Within u) (hf : Set.MapsTo f unit unit) : Within (f ∘ u) :=
  fun n => hf (hu n)

theorem acc_map (hu : Within u) (hf : ContinuousOn f unit) :
    acc (f ∘ u) = f '' acc u := by
  have cont {x : ℝ} {k : ℕ → ℕ} (hx : x ∈ unit) (h : Tendsto (u ∘ k) atTop (𝓝 x)) :
      Tendsto (f ∘ u ∘ k) atTop (𝓝 (f x)) :=
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h,.of_forall fun n => hu (k n)⟩)
  ext y
  constructor
  · rintro ⟨k,hk,ht⟩
    obtain ⟨x,hx,l,hl,he⟩ := isCompact_Icc.tendsto_subseq
      (x := u ∘ k) (fun n => hu (k n))
    have hv : Tendsto (u ∘ k ∘ l) atTop (𝓝 x) := he
    exact ⟨x,⟨_,hk.comp hl,hv⟩,tendsto_nhds_unique (cont hx hv) (ht.comp hl.tendsto_atTop)⟩
  rintro ⟨x,hx,rfl⟩
  have hm := hu.member hx
  obtain ⟨k,hk,ht⟩ := hx
  exact ⟨k,hk,cont hm ht⟩

theorem hull_map (hu : Within u) (hb : Set.MapsTo f unit unit)
    (hm : MonotoneOn f unit) (hf : ContinuousOn f unit) :
    hull (f ∘ u) = f '' hull u := by
  have hv := hu.map hb
  have he := hu.acc_map hf
  have h := hu.endpoints
  have hl := hu.member h.1
  have hh := hu.member h.2
  have hx : liminf u atTop ≤ limsup u atTop := (hu.cover h.2).1
  have H := hv.endpoints
  rw [he] at H
  obtain ⟨⟨a,ha,hfa⟩,b,hb,hfb⟩ := H
  apply Set.Subset.antisymm
  · have hc : ContinuousOn f (Set.Icc (liminf u atTop) (limsup u atTop)) := hf.mono hu.closed
    have t := hc.surjOn_Icc (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx)
    exact (Set.Icc_subset_Icc ((hm hl (hu.member ha) (hu.cover ha).1).trans_eq hfa)
      (hfb.symm.trans_le (hm (hu.member hb) hh (hu.cover hb).2))).trans t
  rintro _ ⟨x,hx,rfl⟩
  have r := hv.cover
  rw [he] at r
  exact ⟨(r ⟨_,h.1,rfl⟩).1.trans (hm hl (hu.closed hx) hx.1),
    (hm (hu.closed hx) hh hx.2).trans (r ⟨_,h.2,rfl⟩).2⟩
end Within

end Spectrum
end Competing
