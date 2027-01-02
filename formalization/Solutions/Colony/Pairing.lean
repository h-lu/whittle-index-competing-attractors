module
public import Solutions.Colony.Flip

/-! Reverse the two ordered C lists via their ranks. The permutation
on every other label is preserved, including all live words. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {x y : Row m p N} {R : ℕ → Prop} {e : Equiv.Perm (Fin N)}

def rank (x : Row m p N) : cohort x ≃ Fin (cohort x).card :=
  Equiv.ofBijective (fun i => ⟨before (label x) (cohort x) i, before_lt i.property _⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨by
      intro i j h
      have hv := congrArg Fin.val h
      rcases lt_trichotomy (label x i) (label x j) with hl|hl|hl
      · exact ((earlier i.property hl).ne hv).elim
      · exact Subtype.ext (inj x hl)
      exact ((earlier j.property hl).ne hv.symm).elim,by rw [Fintype.card_coe,Fintype.card_fin]⟩)

def Pairs (R : ℕ → Prop) (t : ℕ) (x y : Row m p N) (e : Equiv.Perm (Fin N)) :=
  ∀ i, Mirror R t (x i) (y (e i))

namespace Pairs
variable (h : Pairs R t x y e)
include h
theorem member (i) : i ∈ cohort x ↔ e i ∈ cohort y := by
  rw [cohort_iff,cohort_iff];exact (h i).both

def reorder (h : Pairs R t x y e) : cohort x ≃ cohort y where
  toFun i := ⟨e i,(h.member _).mp i.property⟩
  invFun i := ⟨e.symm i,(h.member _).mpr (by rw [e.apply_symm_apply];exact i.property)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply _)
  right_inv i := Subtype.ext (e.apply_symm_apply _)

theorem number : (cohort x).card = (cohort y).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr h.reorder

theorem reverse :
    ∃ d : Equiv.Perm (Fin N), Pairs R t x y d ∧
      (∀ i, ¬lane (x i) → d i = e i) ∧
      ∀ i, lane (x i) → before (label x) (cohort x) i +
        before (label y) (cohort y) (d i) + 1 = (cohort x).card := by
  let g : cohort x ≃ Fin (cohort x).card :=
    (h.reorder.trans (rank y)).trans (finCongr h.number.symm)
  let w := ((rank x).trans Fin.revPerm).trans g.symm
  let d := (Equiv.Perm.ofSubtype w).trans e
  have he (i : cohort x) : d i = e (w i) := by
    simp only [d,Equiv.trans_apply,Equiv.Perm.ofSubtype_apply_of_mem _ i.property]
  have ho (i) (hi : ¬lane (x i)) : d i = e i := by
    have hn : i ∉ cohort x := mt (cohort_iff ..).mp hi
    simp only [d,Equiv.trans_apply,Equiv.Perm.ofSubtype_apply_of_not_mem _ hn]
  refine ⟨d,fun i => ?_,ho,fun i hi => ?_⟩
  · by_cases hi : lane (x i)
    · let j : cohort x := ⟨i,(cohort_iff ..).mpr hi⟩
      have hj : lane (y (d i)) := by
        rw [show d i = _ from he j]
        exact (cohort_iff ..).mp ((h.member _).mp (w j).property)
      rcases lane_iff.mp hi with hx|hx <;> rcases lane_iff.mp hj with hy|hy <;>
        rw [hx,hy] <;> exact .c (by simp) (by simp)
    rw [ho i hi];exact h i
  let j : cohort x := ⟨i,(cohort_iff ..).mpr hi⟩
  have hl : g (w j) = (rank x j).rev := g.apply_symm_apply _
  have hv : before (label y) (cohort y) (e (w j)) = (rank x j).rev.val := congrArg Fin.val hl
  rw [show d i = _ from he j,hv]
  change (rank x j).val + (rank x j).rev.val + 1 = _
  rw [Fin.val_rev];omega

end Pairs

end Colony
end Competing
