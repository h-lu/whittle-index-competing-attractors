module
public import Solutions.Chance.Series

/-! Independent replacement of the draw at a particular date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable (μ : Chance X) {n t : ℕ} (x : X)

theorem refresh (ht : t < n) (f : (ℕ → X) → ℝ) :
    (μ.series n x).E f = (μ.series n x).E (fun z => μ.E fun y => f (update z t y)) := by
  have hh := replace (fun _ => μ) (fun _ => x)
    (singleton_subset_iff.mpr (mem_range.mpr ht))
  rw [series,hh,E_bind,E_bind]
  apply congr
  intro z
  rw [show ({t} : Finset ℕ) = Insert.insert t ∅ from rfl,sample _ _ (notMem_empty _),sample _ _ (notMem_empty _)]
  simp only [empty,E_pure,update_idem,Chance.const]

theorem coord (ht : t < n) (f : X → ℝ) :
    (μ.series n x).E (fun z => f (z t)) = μ.E f := by
  rw [refresh μ x ht];simp only [update_self,const]

theorem simultaneous (s : Finset ℕ) (hs : s ⊆ range n) (p : ℕ → X → Prop) :
    (μ.series n x).pr (fun z => ∀ t ∈ s, p t (z t)) = ∏ t ∈ s, μ.pr (p t) := by
  have he (z : ℕ → X) : ind (∀ t ∈ s, p t (z t)) = ∏ t ∈ s, ind (p t (z t)) := by
    by_cases h : ∀ t ∈ s, p t (z t)
    · rw [yes h];exact (prod_eq_one (fun i hi => yes (h i hi))).symm
    rw [no h];push Not at h
    obtain ⟨i,hi,hv⟩ := h
    exact (prod_eq_zero hi (no hv)).symm
  rw [pr,series]
  simp only [he]
  rw [localize _ _ (fun _ => x) hs (fun u v h => prod_congr rfl fun i hi => by rw [h i hi])]
  exact product _ _ _ (fun i z => ind (p i z))

end Chance
end Competing
