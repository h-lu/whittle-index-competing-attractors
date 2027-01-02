module
public import Solutions.Colony.Order

/-! Total and active C labels on the actual grid. Crossing tests use the
unclipped comparisons, including in the exceptional case of an empty cohort. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

def lane (z : Node m p) : Prop := D₀ m p < num z ∧ num z ≤ C₂ m p

theorem lane_iff {z : Node m p} : lane z ↔ z = ctrl (c1 m) ∨ z = ctrl (c2 m) := by
  have ⟨h₁,h₂,_⟩ := neighbors m p
  rw [← num.injective.eq_iff (a := z) (b := ctrl (c1 m)),
    ← num.injective.eq_iff (a := z) (b := ctrl (c2 m))]
  change _ ↔ num z = C₁ m p ∨ num z = C₂ m p
  unfold lane
  simp only [Fin.lt_def,Fin.le_def,Fin.ext_iff] at *
  omega

theorem lane_ctrl (i : Ctrl m) : lane (ctrl i : Node m p) ↔ ref i = false := by
  rw [lane_iff,ref];simp [Fin.le_def,Fin.ext_iff,d0,c1,c2];omega

variable (x : Row m p N)
def high := univ.filter (fun i => above (x i))
def cohort := univ.filter (fun i => lane (x i))
def taken (K : ℕ) := (cohort x).filter (fun i => take K x i)
def rise (K : ℕ) := 20*(high x).card + 13*(cohort x).card ≤ 20*K
def fall (K : ℕ) := 20*K ≤ 20*(high x).card + 7*(cohort x).card

@[simp] theorem high_iff (i) : i ∈ high x ↔ above (x i) = true := by
  rw [high,mem_filter];exact and_iff_right (mem_univ _)
@[simp] theorem cohort_iff (i) : i ∈ cohort x ↔ lane (x i) := by simp [cohort]
@[simp] theorem taken_iff (i K) : i ∈ taken x K ↔ lane (x i) ∧ place x i < K := by
  rw [taken,mem_filter,cohort_iff];exact and_congr Iff.rfl decide_eq_true_iff

theorem first_place {i} (hi : lane (x i)) :
    place x i = (high x).card + before (label x) (cohort x) i := by
  have hd : Disjoint (high x) ((cohort x).filter fun j => label x j < label x i) := by
    refine disjoint_left.mpr fun j hj hv => ?_
    exact ((cohort_iff ..).mp (mem_filter.mp hv).1).1.not_ge (above_iff _ |>.mp ((high_iff ..).mp hj))
  rw [place,before,before,← card_union_of_disjoint hd]
  congr 1
  ext j
  rw [mem_union,high_iff,above_iff,mem_filter,mem_filter,cohort_iff,and_iff_right (mem_univ _)]
  have ht : label x j < label x i ↔ num (x j) < num (x i) ∨
    num (x j) = num (x i) ∧ j < i := Prod.Lex.lt_iff
  rw [ht]
  unfold lane at *
  simp only [Fin.lt_def,Fin.le_def,Fin.ext_iff] at *
  omega

theorem amount (K : ℕ) :
    (taken x K).card = min (cohort x).card (K-(high x).card) := by
  rw [← first (inj x)]
  congr 1
  ext i
  rw [taken_iff,mem_filter,cohort_iff]
  refine and_congr_right fun hx => ?_
  rw [first_place _ hx];omega

theorem up {K} (h : 0 < (cohort x).card) :
    rise x K ↔ 13*(cohort x).card ≤ 20*(taken x K).card := by
  rw [amount];unfold rise;omega

theorem down {K} (h : 0 < (cohort x).card) :
    fall x K ↔ 20*(taken x K).card ≤ 7*(cohort x).card := by
  rw [amount];unfold fall;omega

end Colony
end Competing
