module
public import Solutions.Chance.Events

/-! Finite products, with no finiteness requirement on the coordinate space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

theorem inhabited (μ : Chance X) : Nonempty X := by
  by_contra hn
  have hh : μ.E (fun _ => 1) = μ.E (fun _ => 0) :=
    μ.congr fun x => (hn ⟨x⟩).elim
  simp at hh

def point (μ : Chance X) := Classical.choice μ.inhabited

variable [Fintype I] (μ : I → Chance X)
def batch := over μ univ (fun i => (μ i).point)

theorem all (x : I → X) [DecidableEq I] : over μ univ x = batch μ := by
  have : ‹DecidableEq I› = Classical.typeDecidableEq I := Subsingleton.elim ..
  cases this
  exact ext fun f => source μ x _ (f := f) fun _ _ h => congrArg _ (funext fun i => h i (mem_univ _))

theorem E_prod (f : I → X → ℝ) :
    (batch μ).E (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).E (f i) :=
  product μ _ _ f

theorem marginal (i : I) (f : X → ℝ) : (batch μ).E (fun x => f (x i)) = (μ i).E f := by
  unfold batch
  rw [localize μ _ (fun j => (μ j).point) (subset_univ {i})
    (fun x y h => congrArg f (h i (mem_singleton_self _)))]
  rw [show ({i} : Finset I) = Insert.insert i ∅ from rfl,sample _ _ (notMem_empty _)]
  simp

theorem ext_pm {μ ν : Chance X} (h : ∀ x, μ.pm x = ν.pm x) : μ = ν := by
  obtain ⟨s,hs⟩ := μ.finite
  obtain ⟨t,ht⟩ := ν.finite
  ext f
  rw [μ.expansion (s := s ∪ t) (fun f g he => hs f g fun _ hi => he _ (mem_union_left _ hi)),
    ν.expansion (s := s ∪ t) (fun f g he => ht f g fun _ hi => he _ (mem_union_right _ hi))]
  simp_rw [h]

theorem atom_prod (x y : I → X) :
    ind (x = y) = ∏ i, ind (x i = y i) := by
  by_cases he : x = y
  · subst y;simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [no he,prod_eq_zero (mem_univ i) (no hi)]

theorem joint {ν τ : Chance (I → X)}
    (h : ∀ f : I → X → ℝ, ν.E (fun x => ∏ i, f i (x i)) = τ.E (fun x => ∏ i, f i (x i))) :
    ν = τ := by
  apply ext_pm
  intro x
  change ν.E (fun y => ind (y = x)) = τ.E (fun y => ind (y = x))
  simp only [atom_prod]
  exact h (fun i a => ind (a = x i))

theorem pm_batch (x : I → X) : (batch μ).pm x = ∏ i, (μ i).pm (x i) := by
  change (batch μ).E (fun y => ind (y = x)) = _
  simp only [atom_prod]
  exact E_prod μ (fun i a => ind (a = x i))

theorem batch_map (g : I → X → Y) :
    (batch μ).map (fun x i => g i (x i)) = batch (fun i => (μ i).map (g i)) :=
  joint fun f => (E_prod μ (fun i x => f i (g i x))).trans (E_prod (fun i => (μ i).map (g i)) f).symm

theorem batch_pure (x : I → X) : batch (fun i => pure (x i)) = pure x :=
  joint fun f => E_prod (fun i => pure (x i)) f

theorem batch_bind (g : I → X → Chance Y) :
    (batch μ).bind (fun x => batch fun i => g i (x i)) = batch (fun i => (μ i).bind (g i)) := by
  apply joint
  intro f
  rw [E_bind,E_prod]
  simp only [E_prod]
  exact E_prod μ (fun i a => (g i a).E (f i))

theorem batch_reindex [Fintype J] (a : I ≃ J) :
    (batch μ).map (fun x j => x (a.symm j)) = batch (fun j => μ (a.symm j)) := by
  apply joint
  intro f
  rw [E_map,E_prod]
  simp only [← a.prod_comp,Equiv.symm_apply_apply]
  exact E_prod μ (fun i => f (a i))

end Chance
end Competing
