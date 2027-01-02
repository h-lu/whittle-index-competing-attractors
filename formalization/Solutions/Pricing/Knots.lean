module
public import Solutions.Lemma2_3

/-! Positive prefix sums force a charged advantage to decrease strictly,
including intervals that contain several memory prices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Pricing
variable {d : ℕ} {v t : State d → ℝ} {x y : ℝ}

def Prefix (s : Finset (State d)) : Prop := ∀ i ∈ s, ∀ j, j < i → j ∈ s
def Increments (t : State d → ℝ) : Prop := ∀ s, Prefix s → 0 < 1 + ∑ j ∈ s, t j
def high (v : State d → ℝ) (x : ℝ) := univ.filter fun j => x < v j
def knots (v : State d → ℝ) (x y : ℝ) := univ.filter fun j => x < v j ∧ v j < y
def price (t v : State d → ℝ) (x : ℝ) := x - ∑ j, t j * max (v j - x) 0

theorem high_prefix (hv : StrictAnti v) (x : ℝ) : Prefix (high v x) := by
  intro i hi j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (hv hj)⟩

theorem affine (h : x ≤ y) (he : ∀ j, x < v j → v j < y → t j = 0) :
    price t v y - price t v x = (y-x)*(1 + ∑ j ∈ high v x, t j) := by
  have ht (j) : t j * max (v j - x) 0 - t j * max (v j - y) 0 =
      (y-x)*(if x < v j then t j else 0) := by
    by_cases hx : x < v j
    · rw [ite_eq_left hx,max_eq_left (sub_nonneg.mpr hx.le)]
      rcases le_or_gt y (v j) with hy|hy
      · rw [max_eq_left (sub_nonneg.mpr hy)];ring
      rw [he j hx hy];ring
    rw [ite_eq_right hx,max_eq_right (sub_nonpos.mpr (not_lt.mp hx)),
      max_eq_right (sub_nonpos.mpr ((not_lt.mp hx).trans h))]
    ring
  have hh := sum_congr (s₁ := univ) rfl fun j _ => ht j
  simp only [sum_sub_distrib,← mul_sum,← sum_filter] at hh
  unfold price high
  linarith

theorem price_mono (ht : Increments t) (hv : StrictAnti v) : StrictMono (price t v) := by
  intro x y h
  suffices ∀ n : ℕ, ∀ a b : ℝ, a < b → (knots v a b).card ≤ n → price t v a < price t v b from
    this _ x y h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hm
    by_cases hs : (knots v a b).Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨_,hai,hib⟩ := mem_filter.mp hi
      have hu : knots v a (v i) ⊂ knots v a b := by
        refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1,
          (mem_filter.mp hj).2.2.trans hib⟩,?_⟩
        exact fun hv => (lt_irrefl _ (mem_filter.mp (hv hi)).2.2)
      have hw : knots v (v i) b ⊂ knots v a b := by
        refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,hai.trans (mem_filter.mp hj).2.1,
          (mem_filter.mp hj).2.2⟩,?_⟩
        exact fun hv => (lt_irrefl _ (mem_filter.mp (hv hi)).2.1)
      exact (ih _ ((card_lt_card hu).trans_le hm) _ _ hai le_rfl).trans
        (ih _ ((card_lt_card hw).trans_le hm) _ _ hib le_rfl)
    apply sub_pos.mp
    rw [affine hab.le (fun j ha hb => (hs ⟨j,mem_filter.mpr ⟨mem_univ _,ha,hb⟩⟩).elim)]
    exact mul_pos (sub_pos.mpr hab) (ht _ (high_prefix hv a))

end Competing.Pricing
