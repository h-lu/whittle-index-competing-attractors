module
public import Solutions.Colony.Pairing

/-! Complementary population cutoffs and their exact mirror boundary. -/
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
namespace Pairs
variable (h : Pairs R t x y e)
include h

theorem capacity (ht : R t) : (high x).card + (high y).card + (cohort x).card = N := by
  have hs (s : Finset (Fin N)) : s.card = ∑ i, if i ∈ s then 1 else (0:ℕ) := by simp
  rw [hs (high x),hs (high y),hs (cohort x),← Equiv.sum_comp e (fun i => if i ∈ high y then 1 else (0:ℕ)),
    ← sum_add_distrib,← sum_add_distrib]
  refine (sum_congr (g := fun _ => (1:ℕ)) rfl fun i _ => ?_).trans (by simp)
  simp only [high_iff,cohort_iff,(h i).sides ht]
  by_cases hi : lane (x i)
  · have hn : above (x i) ≠ true := fun he => hi.1.not_ge ((above_iff _).mp he)
    simp [hn,hi]
  cases above (x i) <;> simp [hi]

theorem opposite (ht : R t) (hk : K+L = N) :
    rise x K ↔ fall y L := by
  unfold rise fall
  have := h.capacity ht;have := h.number;omega

theorem choices (a : ℕ) (hk : K+L = N) :
    ∃ d, Pairs R t x y d ∧ ∀ i, Opposed R t (x i) (y (d i))
      (policy R a false K t x i) (policy R a true L t y (d i)) := by
  obtain ⟨d,hd,_,hr⟩ := h.reverse
  refine ⟨d,hd,fun i => ?_⟩
  by_cases hx : lane (x i)
  · have hy := (hd i).both.mp hx
    rw [Opposed,ite_eq_left hx,policy,policy]
    constructor
    · intro ht
      simp only [ht,hx,hy,and_self,↓reduceIte]
      split
      · rfl
      rw [take,take,first_place _ hx,first_place _ hy]
      have hh := h.capacity ht
      have hg := hr i hx
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',
        decide_eq_false_iff_not];omega
    intro ht
    have hz {z : Node m p} (hz : lane z) : normal z = false := by
      rcases lane_iff.mp hz with rfl|rfl <;> simp [normal]
    simp only [ht,false_and,↓reduceIte,hz hx,hz hy,and_self]
  have hy := mt (hd i).both.mpr hx
  simp only [Opposed,policy,hx,hy,and_false,↓reduceIte,and_self]

end Pairs

end Colony
end Competing
