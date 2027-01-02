module
public import Solutions.Balance.Orbit
public import Solutions.Excursion.Cheap

/-! Uniform cheap access when both target points depend continuously on quota. Compactness reduces the claim to the fixed-target entrance theorem on finitely many quota neighborhoods. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
namespace Balance
variable {d : ℕ} {D : Arm d} {C : Construction d}
  {F : ℝ → Bool → V d} {q e ρ : ℝ} {S : Set ℝ} {b : Budget}

/-- From each point of the simplex one of the two prescribed points has zero passage cost. -/
def reach (D : Arm d) (S : Set ℝ) (F : ℝ → Bool → V d) :=
  ∀ q ∈ S, ∀ x, simplex x → ∃ i, simplex (F q i) ∧ D.passage q x (F q i) = 0

def contains (F : ℝ → Bool → V d) (ρ q : ℝ) := {x | ∃ i, ‖x - F q i‖ ≤ ρ}

theorem reach_of (hc : Calendar.Prepared C)
    (hf : ∀ q ∈ C.J.closed, ∀ i, center C q (F q i) i) :
    reach C.D C.J.closed F := by
  intro q hq x hx
  have hg := hc.data.1
  have hd := hc.dynamics.1 q hq
  have ht := hd.2.2.2.2.2.1
  obtain ⟨E,hE,he⟩ := (ht.min_zero hg.1 hg.pos hx).1
  rcases hc.entrances q hq E hE with h|h
  · refine ⟨false,?_⟩
    rw [show F q false = C.π from hf q hq false]
    have hv := (hd.2.2.1 _).mpr rfl
    exact ⟨hc.regions.2.2.1,Arm.free_after hg.1 hg.pos hx hE hv.orbit
      (mem_singleton_self _) he h⟩
  have hy : F q true ∈ C.H q := hf q hq true
  have ho := hc.regions.site hq
  exact ⟨true,ho.simplex hg.1 hy,Arm.free_after hg.1 hg.pos hx hE ho hy he h⟩

theorem local_set (hs : IsCompact S) (hc : ∀ i, Continuous fun r => F r i)
    (hr : 0 < ρ) (q : ℝ) :
    ∃ U ∈ 𝓝[S] q, U ⊆ S ∧ IsCompact U ∧
      ∀ r ∈ U, ∀ i, ‖F r i - F q i‖ ≤ ρ/4 := by
  let U := ⋂ i, {r | ‖F r i - F q i‖ ≤ ρ/4}
  have hf (i) : Continuous fun r => ‖F r i - F q i‖ := ((hc i).sub continuous_const).norm
  have hcl : IsClosed U := isClosed_iInter (fun i => isClosed_le (hf i) continuous_const)
  have hu : U ∈ 𝓝 q := iInter_mem.mpr fun i => (hf i).continuousAt.preimage_mem_nhds
    (Iic_mem_nhds (by simp;positivity))
  exact ⟨S ∩ U,inter_mem_nhdsWithin _ hu,Set.inter_subset_left,hs.inter_right hcl,
    fun _ h i => Set.mem_iInter.mp h.2 i⟩

def nearby (D : Arm d) (h : D.Stochastic) (F : ℝ → Bool → V d) (ρ e : ℝ)
    (b : Budget) := ∃ Y : Set (V d), Y ⊆ contains F ρ b.alpha ∧
    (Arm.wChain h b).absorbing (Cell.isIn Y) ∧
    ∀ x : Cell d b, (Arm.wChain h b).duration (Cell.isIn Y) x ≤ b.decay (-e)

theorem reach.quick (ha : reach D S F) (hd : D.Stochastic) (hp : D.positive)
    (hs : IsCompact S) (hc : ∀ i, Continuous fun r => F r i) (hr : 0 < ρ) (he : 0 < e) :
    ∀ᶠ b in budgets S, nearby D hd F ρ e b := by
  apply hs.induction_on (p := fun U => ∀ᶠ b in budgets U, nearby D hd F ρ e b)
  · exact (budgets.quota _).mono fun _ h => h.elim
  · exact fun _ _ hu hh => hh.filter_mono (budgets.mono hu)
  · intro U V hu hv
    obtain ⟨a,ha⟩ := uniformLarge_iff.mpr hu
    obtain ⟨b,hb⟩ := uniformLarge_iff.mpr hv
    refine uniformLarge_iff.mp ⟨max a b,?_⟩
    rintro x hx (h|h)
    · exact ha x ((le_max_left ..).trans hx) h
    exact hb x ((le_max_right ..).trans hx) h
  intro q _
  obtain ⟨U,hu,hsub,hcomp,hU⟩ := local_set hs hc hr q
  let Y := contains F (ρ/2) q
  have ha' : D.access U Y := by
    intro r h x hx
    obtain ⟨i,hi,hp⟩ := ha r (hsub h) x hx
    refine ⟨_,hi,hp,ρ/8,by positivity,fun z hz => ⟨i,?_⟩⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F r i) _).trans (by
      linarith only [hz.2,hU r h i,tv_norm z (F r i)])
  refine ⟨U,hu,?_⟩
  filter_upwards [budgets.quota U,ha'.duration hd hp hcomp he] with b hq hh
  refine ⟨Y,?_,hh⟩
  rintro z ⟨i,hi⟩
  refine ⟨i,(norm_sub_le_norm_sub_add_norm_sub _ (F q i) _).trans ?_⟩
  rw [norm_sub_rev (F q i)]
  linarith only [hi,hU b.alpha hq i,hr]

end Balance
end Competing
