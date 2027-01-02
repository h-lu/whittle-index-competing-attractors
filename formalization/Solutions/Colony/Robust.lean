module
public import Solutions.Colony.Watch

/-! Under arbitrary replacements of a labels, the rank of an unchanged C
label increases by at most a. The argument does not sum rank losses over lags. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node
namespace Colony
variable {m p N K L t u : ℕ}

variable {R : ℕ → Prop} {x y : Row m p N} {s : Finset (Fin N)}

def Compares (R : ℕ → Prop) (t : ℕ) (s : Finset (Fin N)) (x y : Row m p N) :=
  ∀ i ∉ s, Watch R t (x i) (y i)

namespace Compares
variable (h : Compares R t s x y) (ht : R t)
include h

theorem common {i} (hi : i ∉ s) (ha : lane (x i)) : y i = x i := by
  rcases lane_iff.mp ha with hh|hh <;> exact ((h i hi).match_ctrl _).mpr hh |>.trans hh.symm

include ht

theorem rank {i} (hi : i ∉ s) (ha : lane (x i)) : place y i ≤ place x i + s.card := by
  unfold place before
  apply changed
  intro j hj hv
  apply mem_filter.mpr
  refine ⟨mem_univ _,Prod.Lex.lt_iff.mpr ?_⟩
  have h' : num (y j) < num (y i) ∨ num (y j) = num (y i) ∧ j < i :=
    Prod.Lex.lt_iff.mp (mem_filter.mp hv).2
  rw [h.common hi ha] at h'
  rcases h' with hl|⟨he,hl⟩
  · exact Or.inl ((h j hj).ranked ht ha hl)
  have h₀ : lane (x j) := (h j hj).lane_eq.mpr ((num.injective he).symm ▸ ha)
  rw [h.common hj h₀] at he
  exact Or.inr ⟨he,hl⟩

theorem activations {i} (hi : i ∉ s) (ha : lane (x i))
    (hk : K + s.card ≤ L) (htk : take K x i = true) : take L y i = true :=
  decide_eq_true (lt_of_le_of_lt (h.rank ht hi ha)
    (lt_of_lt_of_le (Nat.add_lt_add_right (of_decide_eq_true htk) _) hk))

theorem hit (hk : K + 2*s.card ≤ L) (hc : rise x K) : rise y L := by
  have hp : (high y).card ≤ (high x).card + s.card :=
    changed fun i hi hv => (high_iff ..).mpr ((h i hi).visible ht ((high_iff ..).mp hv))
  have hn : (cohort y).card ≤ (cohort x).card + s.card :=
    changed fun i hi hv => (cohort_iff ..).mpr ((h i hi).lane_eq.mpr ((cohort_iff ..).mp hv))
  unfold rise at *;omega

theorem full (hk : K + 2*s.card ≤ L) (hc : fall y L) : fall x K := by
  have hp : (high y).card ≤ (high x).card + s.card :=
    changed fun i hi hv => (high_iff ..).mpr ((h i hi).visible ht ((high_iff ..).mp hv))
  have hn : (cohort y).card ≤ (cohort x).card + s.card :=
    changed fun i hi hv => (cohort_iff ..).mpr ((h i hi).lane_eq.mpr ((cohort_iff ..).mp hv))
  unfold fall at *;omega

end Compares

end Colony
end Competing
