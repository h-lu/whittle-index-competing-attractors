module
public import Solutions.Chance.Batch

/-! Relations for simultaneous tests. The product and reindexing laws are
sufficient for an adaptive relabelling of the reset cohorts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

def Link (R : X → Y → Prop) (μ : Chance X) (ν : Chance Y) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ), (∀ x y, R x y → f x = g y) → μ.E f = ν.E g

variable {R : X → Y → Prop} {μ : Chance X} {ν : Chance Y}

theorem Link.ext [Fintype X] [Fintype Y]
    (h : ∀ (f : X → ℚ) (g : Y → ℚ), (∀ x y, R x y → f x = g y) →
      μ.E (fun x => f x) = ν.E (fun y => g y)) : Link R μ ν := by
  intro f g he
  let s := univ.image f ∪ univ.image g
  let a (v z : ℝ) : ℚ := if v = z then 1 else 0
  have hl (v : ℝ) (hv : v ∈ s) : (∑ z ∈ s, (a v z:ℝ)*z) = v := by
    simp [a,hv,apply_ite Rat.cast]
  have hh (z) := h (fun x => a (f x) z) (fun y => a (g y) z) fun x y hr => by rw [he x y hr]
  have hv : μ.E f = μ.E (fun x => ∑ z ∈ s, (a (f x) z:ℝ)*z) :=
    μ.congr fun x => (hl _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))).symm
  have hw : ν.E g = ν.E (fun x => ∑ z ∈ s, (a (g x) z:ℝ)*z) :=
    ν.congr fun x => (hl _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))).symm
  rw [hv,hw];simp only [sum,right,hh]

variable [dec : DecidableEq I] {U : I → X → Y → Prop}
    {M : I → Chance X} {V : I → Chance Y}

theorem Link.coordinate (h : ∀ i, Link (U i) (M i) (V i)) (s : Finset I) (x y)
    (hc : ∀ i ∉ s, U i (x i) (y i)) :
    Link (fun u v => ∀ i, U i (u i) (v i)) (Chance.over M s x) (Chance.over V s y) := by
  induction s using Finset.induction_on generalizing x y with
  | empty => rw [empty,empty];exact fun _ _ he => he x y (fun i => hc i (notMem_empty _))
  | @insert i s hi ih =>
    intro f g he
    rw [sample _ _ hi,sample _ _ hi]

    have hn (u : X) (v : Y) (hu : U i u v) :
        (Chance.over M s x).E (fun a => f (update a i u)) =
        (Chance.over V s y).E (fun b => g (update b i v)) := by
      have hc' (j) (hj : j ∉ s) : U j (update x i u j) (update y i v j) := by
        by_cases h' : j = i
        · subst j;simp only [update_self];exact hu
        rw [update_of_ne h',update_of_ne h']
        exact hc j (by simp [h',hj])
      refine (couple M x (update x i u) (s := s) (g := f) ?_).trans
        ((ih _ _ hc' f g he).trans (couple V _ y ?_))
      · intro a b hr ho
        refine congrArg _ (funext fun j => ?_)
        by_cases h' : j = i
        · subst j;rw [update_self,(ho _ hi).2,update_self]
        rw [update_of_ne h']
        by_cases hs : j ∈ s
        · exact hr _ hs
        rw [(ho _ hs).1,(ho _ hs).2,update_of_ne h']
      · intro a b hr ho
        refine congrArg _ (funext fun j => ?_)
        by_cases h' : j = i
        · subst j;rw [update_self,(ho _ hi).1,update_self]
        rw [update_of_ne h']
        by_cases hs : j ∈ s
        · exact hr _ hs
        rw [(ho _ hs).1,(ho _ hs).2,update_of_ne h']
    exact h i _ _ hn

omit dec in
theorem Link.batch [Fintype I] (h : ∀ i, Link (U i) (M i) (V i)) :
    Link (fun u v => ∀ i, U i (u i) (v i)) (batch M) (batch V) :=
  Link.coordinate (dec := Classical.typeDecidableEq I) h univ (fun i => (M i).point) (fun i => (V i).point)
    (fun _ hi => (hi (mem_univ _)).elim)

end Chance
end Competing
