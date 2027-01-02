module
public import Solutions.Pricing.Index

/-! In either memory block all positive differences precede the
negative ones. It suffices to check the single cut between blocks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Pricing
variable {d : ℕ} {t : State d → ℚ} {s H : Finset (State d)}

def ordered (t : State d → ℚ) (H : Finset (State d)) : Prop :=
  ∀ j ∈ H, ∀ k ∈ H, t j < 0 → 0 < t k → k < j

theorem partial_bound (hs : Prefix s) (ho : ordered t H) :
    0 ≤ ∑ j ∈ s ∩ H, t j ∨ ∑ j ∈ H, t j ≤ ∑ j ∈ s ∩ H, t j := by
  by_cases h : ∀ j ∈ s ∩ H, 0 ≤ t j
  · exact Or.inl (sum_nonneg h)
  push Not at h
  obtain ⟨i,hi,hneg⟩ := h
  right
  rw [← sum_sdiff (inter_subset_right (s₁ := s) (s₂ := H))]
  apply add_le_of_nonpos_left
  refine sum_nonpos fun k hk => le_of_not_gt fun hpos => ?_
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  obtain ⟨his,hiH⟩ := mem_inter.mp hi
  exact hk' (mem_inter.mpr ⟨hs _ his _ (ho i hiH k hk hneg hpos),hk⟩)

theorem check_prefix (hs : Prefix s) (hh : Prefix H) (ht : ∑ j, t j = 0)
    (ha : 0 < 1 + ∑ j ∈ H, t j) (ho : ordered t H) (ho' : ordered t Hᶜ) :
    0 < 1 + ∑ j ∈ s, t j := by
  by_cases hu : s ⊆ H
  · have h := partial_bound hs ho
    rw [inter_eq_left.mpr hu] at h
    rcases h with h|h <;> linarith
  have hv : H ⊆ s := by
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hu
    intro j hj
    exact hs i hi j (lt_of_not_ge fun he => hi' (he.eq_or_lt.elim (fun he => he ▸ hj) (hh j hj i)))
  have hw := sum_add_sum_compl H t
  rw [ht] at hw
  have he := sum_sdiff (f := t) hv
  rw [sdiff_eq_inter_compl] at he
  rcases partial_bound hs ho' with h|h <;> linarith

end Competing.Pricing
