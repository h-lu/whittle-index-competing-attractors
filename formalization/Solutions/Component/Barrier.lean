module
public import Solutions.Component.Limit

/-! A continuous observable with a strict threshold on the limiting
vertices has the same threshold on all sufficiently fine lists. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Function
namespace Competing
variable {d : ℕ} {f : V d → V d} {x u v : V d} {g : V d → ℝ} {c e : ℝ}

namespace Round

theorem fine (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ cluster f x, g z ≤ c → g (f z) < c) :
    ∃ e > 0, ∀ (r : Round f x e) i, g (r.p i) ≤ c → g (r.p (i+1)) < c := by
  by_contra! hh
  choose r i hi hj using fun n => hh _ (meshError_pos n)
  obtain ⟨z,_,φ,hφ,ht⟩ := (simplex_compact d).tendsto_subseq
    (x := fun n => (r n).p (i n)) fun _ => Round.valid ..
  have ha := meshError_tendsto.comp hφ.tendsto_atTop
  have hz := limit (f := f) (x := x) ht ha (fun n => (r (φ n)).vertex _)
  have hv := shift_limit (a := meshError ∘ φ) (fun n => r (φ n)) (i ∘ φ) hf ha ht
  exact (h z hz (le_of_tendsto' ((hg.tendsto _).comp ht) fun n => hi (φ n))).not_ge
    (ge_of_tendsto' ((hg.tendsto _).comp hv) fun n => hj (φ n))

theorem below (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ cluster f x, g z ≤ c → g (f z) < c)
    (hu : u ∈ cluster f x) (h₀ : g u ≤ c) (hv : v ∈ cluster f x) : g v ≤ c := by
  obtain ⟨a,ha,hstep⟩ := fine hf hg h
  have prop (r : Round f x a) (i : ℕ) (hi : g (r.p i) ≤ c) (j : ℕ) : g (r.p j) ≤ c := by
    obtain ⟨k,hk,he⟩ := r.from_after i j
    rw [← he]
    clear he
    induction k, hk using Nat.le_induction with
    | base => exact hi
    | succ k _ ih => exact (hstep r k ih).le
  have hbase : g x ≤ c := by
    have hr := Set.mem_iInter₂.mp (forward hf hu) a ha
    obtain ⟨_,hi,⟨r,i,rfl⟩⟩ := mem_closure_iff_nhds.mp hr _
      (hg.continuousAt.preimage_mem_nhds (gt_mem_nhds (h u hu h₀)))
    simpa [r.base] using prop r i (le_of_lt hi) 0
  refine closure_minimal (s := vertices f x a) ?_ (isClosed_le hg continuous_const)
    (Set.mem_iInter₂.mp hv _ ha)
  rintro _ ⟨r,i,rfl⟩
  exact prop r 0 (by rwa [r.base]) i

end Round

structure Component (f : V d → V d) (S : Set (V d)) : Prop where
  nonempty : S.Nonempty
  compact : IsCompact S
  valid : ∀ ⦃x⦄, x ∈ S → simplex x
  maps : Set.MapsTo f S S
  onto : ∀ ⦃x⦄, x ∈ S → ∃ z ∈ S, f z = x
  below : ∀ {g : V d → ℝ} {c}, Continuous g →
    (∀ z ∈ S, g z ≤ c → g (f z) < c) →
      ∀ ⦃u⦄, u ∈ S → g u ≤ c → ∀ ⦃v⦄, v ∈ S → g v ≤ c

theorem Arm.chain.component {D : Arm d} {q : ℝ} (h : D.chain q x) (hd : D.Stochastic) (k) :
    ∃ S, Component ((D.fluid q)^[k]) S ∧ x ∈ S := by
  have hf := (D.fluid_continuous q).iterate k
  have hx := Round.member (fun _ => h.blocks hd k)
  exact ⟨_,⟨⟨_,hx⟩,Round.compact _ _,fun _ => Round.simple,fun _ => Round.forward hf,
    fun _ => Round.onto hf,fun {_ _} hg hb {_} hu h₀ {_} hv => Round.below hf hg hb hu h₀ hv⟩,hx⟩

namespace Component
variable {S : Set (V d)} (H : Component f S)
include H

theorem above (hg : Continuous g)
    (h : ∀ z ∈ S, c ≤ g z → c < g (f z))
    (hu : u ∈ S) (h₀ : c ≤ g u) (hv : v ∈ S) : c ≤ g v :=
  neg_le_neg_iff.mp (H.below (c := -c) hg.neg
    (fun z hz hh => neg_lt_neg (h z hz (neg_le_neg_iff.mp hh))) hu (neg_le_neg h₀) hv)

theorem scalar {F : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ z ∈ S, g (f z) = F (g z)) (hm : Monotone F)
    (hfin : {x | F x = x}.Finite) :
    ∃ a, F a = a ∧ ∀ z ∈ S, g z = a := by
  have no (u v) (hu : u ∈ S) (hv : v ∈ S) (h : g u < g v) : False := by
    obtain ⟨a,⟨hl,hr⟩,ha⟩ := (Set.Ioo_infinite h).exists_notMem_finite hfin
    rcases lt_or_gt_of_ne (show F a ≠ a from ha) with h₁|h₁
    · exact hr.not_ge (H.below hg (fun z hz hh => by
        rw [he z hz]; exact (hm hh).trans_lt h₁) hu hl.le hv)
    exact hl.not_ge (H.above hg (fun z hz hh => by
      rw [he z hz]; exact h₁.trans_le (hm hh)) hv hr.le hu)
  obtain ⟨z,hz⟩ := H.nonempty
  have hc (v) (hv : v ∈ S) := le_antisymm (not_lt.mp (no z v hz hv)) (not_lt.mp (no v z hv hz))
  exact ⟨g z,(he z hz).symm.trans (hc _ (H.maps hz)),hc⟩

end Component
end Competing
