module
public import Solutions.Costs.One

/-! Finiteness for orbit and tree minimizations. The function outside
the orbit list is immaterial, so we restrict its domain when counting costs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing

theorem finite_min {X : Type*} {s : Set X} (hs : s.Finite) (hne : s.Nonempty) (f : X → ℝ) :
    ∃ x ∈ s, IsLeast {t | ∃ y ∈ s, t = f y} (f x) := by
  obtain ⟨x,hx,ht⟩ := exists_min_image hs.toFinset f (hs.toFinset_nonempty.mpr hne)
  have hx' := hs.mem_toFinset.mp hx
  refine ⟨x,hx',⟨x,hx',rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ht y (hs.mem_toFinset.mpr hy)

theorem finite_least {s : Set ℝ} (hs : s.Finite) (hne : s.Nonempty) :
    IsLeast s (sInf s) := by
  obtain ⟨x,hx,ht⟩ := finite_min hs hne id
  have he : IsLeast s x := ⟨hx,fun y hy => ht.2 (show y ∈ _ from ⟨y,hy,rfl⟩)⟩
  rw [he.csInf_eq]
  exact he

namespace Arm
variable {d : ℕ} {D : Arm d} {q : ℝ} {E F : Orbit d}

theorem finiteChain.periodic (h : D.finiteChain q) (hD : D.Stochastic) :
    {x | ∃ n, D.period q x n}.Finite := by
  refine Set.Finite.subset h ?_
  rintro x ⟨_,hx⟩
  exact hx.chain hD

theorem finiteChain.orbits (h : D.finiteChain q) (hD : D.Stochastic) :
    {E | D.orbit q E}.Finite := by
  let s := (h.periodic hD).toFinset
  refine s.powerset.finite_toSet.subset (fun E he => mem_powerset.mpr ?_)
  intro x hx
  change D.orbit q E at he
  exact (h.periodic hD).mem_toFinset.mpr ⟨_,he.periodic hD hx⟩

theorem passage_nonneg (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (x y : V d) :
    0 ≤ D.passage q x y := by
  apply Real.sInf_nonneg
  rintro _ ⟨n,p,_,_,_,hp,rfl⟩
  refine sum_nonneg fun j hj => ?_
  have hj' := mem_range.mp hj
  exact oneCost_nonneg hD hP q (hp j hj'.le) (hp (j+1) hj')

theorem between_nonneg (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (E F : Orbit d) :
    0 ≤ D.between q E F := by
  apply Real.sInf_nonneg
  rintro _ ⟨x,_,y,_,rfl⟩
  exact passage_nonneg hD hP q x y

theorem between_min (D : Arm d) (q : ℝ) (he : E.Nonempty) (hf : F.Nonempty) :
    ∃ x ∈ E, ∃ y ∈ F, D.between q E F = D.passage q x y ∧
      ∀ u ∈ E, ∀ v ∈ F, D.passage q x y ≤ D.passage q u v := by
  obtain ⟨⟨x,y⟩,hm,hmin⟩ := exists_min_image (E ×ˢ F)
    (fun a => D.passage q a.1 a.2) (he.product hf)
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have h (u) (hu : u ∈ E) (v) (hv : v ∈ F) : D.passage q x y ≤ D.passage q u v :=
    hmin (u,v) (mem_product.mpr ⟨hu,hv⟩)
  refine ⟨x,hx,y,hy,IsLeast.csInf_eq ⟨⟨x,hx,y,hy,rfl⟩,?_⟩,h⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact h u hu v hv

def treeValues (D : Arm d) (q : ℝ) (E : Orbit d) :=
  {c | ∃ (S : Finset (Orbit d)) (f : Orbit d → Orbit d),
    (∀ F, F ∈ S ↔ D.orbit q F) ∧ E ∈ S ∧ f E = E ∧
    (∀ F ∈ S, f F ∈ S ∧ ∃ n : ℕ, f^[n] F = E) ∧
    c = ∑ F ∈ S.erase E, D.arc q F (f F)}

theorem treeValues_finite (h : D.finiteChain q) (hD : D.Stochastic) (E : Orbit d) :
    (D.treeValues q E).Finite := by
  let s := (h.orbits hD).toFinset
  let price : (↥s → ↥s) → ℝ := fun g =>
    ∑ F ∈ s.erase E, if hF : F ∈ s then D.arc q F (g ⟨F,hF⟩) else 0
  refine (Set.finite_range price).subset ?_
  rintro _ ⟨S,f,hS,_,_,hf,rfl⟩
  have he : S = s := Finset.ext fun F => (hS F).trans ((h.orbits hD).mem_toFinset).symm
  subst S
  let g : ↥s → ↥s := fun x => ⟨f x,(hf _ x.property).1⟩
  refine ⟨g,sum_congr rfl fun F hF => ?_⟩
  rw [dite_eq_left (mem_of_mem_erase hF)]

theorem treeValues_nonempty (h : D.finiteChain q) (hD : D.Stochastic) (hE : D.orbit q E) :
    (D.treeValues q E).Nonempty := by
  let S := (h.orbits hD).toFinset
  have hm : E ∈ S := (h.orbits hD).mem_toFinset.mpr hE
  exact ⟨_, S, fun _ => E, fun _ => (h.orbits hD).mem_toFinset,
    hm,rfl,fun _ _ => ⟨hm,1,rfl⟩,rfl⟩

theorem tree_min (h : D.finiteChain q) (hD : D.Stochastic) (hE : D.orbit q E) :
    IsLeast (D.treeValues q E) (D.tree q E) :=
  finite_least (treeValues_finite h hD _) (treeValues_nonempty h hD hE)

theorem tree_nonneg (hD : D.Stochastic) (hP : D.positive) (q : ℝ) (E : Orbit d) :
    0 ≤ D.tree q E := by
  apply Real.sInf_nonneg
  rintro _ ⟨S,f,_,_,_,_,rfl⟩
  refine sum_nonneg fun F _ => ?_
  unfold arc
  split
  · exact le_rfl
  · exact between_nonneg hD hP ..

theorem u_nonneg (h : D.finiteChain q) (hD : D.Stochastic) (hE : D.orbit q E) :
    0 ≤ D.u q E := by
  obtain ⟨_,_,hm⟩ := finite_min (h.orbits hD) ⟨E,hE⟩ (D.tree q)
  exact sub_nonneg.mpr (hm.csInf_eq.trans_le (hm.2 ⟨E,hE,rfl⟩))

theorem minimizing_exists (h : D.finiteChain q) (hD : D.Stochastic)
    (hn : ∃ E, D.orbit q E) : ∃ E, D.minimizing q E := by
  obtain ⟨F,hF,hm⟩ := finite_min (h.orbits hD) hn (D.tree q)
  exact ⟨F,hF,sub_eq_zero.mpr hm.csInf_eq.symm⟩

theorem rate_min (h : D.finiteChain q) (hD : D.Stochastic)
    (hn : ∃ E, D.orbit q E) (y : V d) :
    ∃ E, D.orbit q E ∧ D.rate q y = D.u q E + D.between q E {y} := by
  obtain ⟨F,hF,hm⟩ := finite_min (h.orbits hD) hn (fun E => D.u q E + D.between q E {y})
  exact ⟨F,hF,hm.csInf_eq⟩

end Arm
end Competing
