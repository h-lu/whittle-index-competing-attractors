module
public import Solutions.Chance.Bind

/-! Independent sampling on any finite set of coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable [DecidableEq I] (μ : I → Chance X) (s : Finset I) (x : I → X)

def put (i : I) (p : Chance (I → X)) :=
  (μ i).bind fun z => p.map fun y => update y i z

theorem put_comm (i j : I) (p : Chance (I → X)) :
    put μ i (put μ j p) = put μ j (put μ i p) := by
  by_cases h : j = i
  · subst j;rfl
  ext f
  simp only [put,E_bind,E_map]
  rw [swap (μ i) (μ j)]
  simp only [update_comm h]

def over := s.toList.foldr (put μ) (pure x)

@[simp] theorem empty : over μ ∅ x = pure x := by simp [over]

theorem insert {i : I} (hi : i ∉ s) :
    over μ (Insert.insert i s) x = put μ i (over μ s x) :=
  (toList_insert hi).foldr_eq' (f := put μ) (fun _ _ _ _ => put_comm μ _ _) _

theorem sample {s : Finset I} {i : I} (hi : i ∉ s) (f : (I → X) → ℝ) :
    (over μ (Insert.insert i s) x).E f =
    (μ i).E (fun z => (over μ s x).E fun y => f (update y i z)) := by
  rw [insert μ s x hi];rfl

theorem union {s t : Finset I} (h : Disjoint s t) :
    over μ (s ∪ t) x = (over μ t x).bind (over μ s) := by
  induction s using Finset.induction_on with
  | empty => rw [empty_union];ext f;simp only [E_bind,Chance.empty,E_pure]
  | @insert i s hi ih =>
    have ⟨ht,hd⟩ := disjoint_insert_left.mp h
    rw [insert_union,insert _ _ _ (notMem_union.mpr ⟨hi,ht⟩),ih hd]
    ext f
    simp only [insert μ s _ hi,put,E_bind,E_map]
    rw [swap (μ i)]

theorem replace {s t : Finset I} (h : s ⊆ t) :
    over μ t x = (over μ (t \ s) x).bind (over μ s) := by
  rw [← union μ x (show Disjoint s (t \ s) from disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 hv),union_sdiff_of_subset h]

theorem outside (f : (I → X) → ℝ)
    (h : ∀ y : I → X, (∀ i ∉ s, y i = x i) → f y = f x) :
    (over μ s x).E f = f x := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [empty];rfl
  | @insert i s hi ih =>
    rw [sample _ _ hi,← (μ i).const (f x)]
    exact (μ i).congr fun z => (ih (fun y => f (update y i z))
      (fun y hy => (h _ fun j hj => by
        rw [update_of_ne ((show j ≠ i from fun he => hj (mem_insert.mpr (Or.inl he)))),hy j (fun h' => hj (mem_insert_of_mem h'))]).trans
        (h _ fun j hj => update_of_ne ((show j ≠ i from fun he => hj (mem_insert.mpr (Or.inl he)))) _ _).symm)).trans
      (h _ fun j hj => update_of_ne ((show j ≠ i from fun he => hj (mem_insert.mpr (Or.inl he)))) _ _)

end Chance
end Competing
