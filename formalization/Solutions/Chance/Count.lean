module
public import Solutions.Chance.Events

/-! Two elementary double counts. The lower bound charges all overlapping pairs. The upper bound uses guaranteed multiplicity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable (μ : Chance X) (s : Finset I) (f : I → X → Prop)
    {p : X → Prop} {a b : ℝ}

theorem weighted (ha : ∀ i ∈ s, μ.pr (f i) ≤ a)
    (hb : ∀ x, p x → ∃ t ⊆ s, b ≤ (t.card : ℝ) ∧ ∀ i ∈ t, f i x) :
    b * μ.pr p ≤ s.card * a := by
  have he : b * μ.pr p ≤ ∑ i ∈ s, μ.pr (f i) := by
    simp only [pr,← mul]
    rw [← μ.sum s (fun x i => ind (f i x))]
    apply μ.mono
    intro x
    by_cases hx : p x
    · obtain ⟨t,ht,hn,hf⟩ := hb x hx
      rw [yes hx,mul_one]
      apply hn.trans
      calc
        _ = ∑ i ∈ t, ind (f i x) := by
          rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => yes (hf i hi)),sum_const];simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => ind₀ _)
    rw [no hx,mul_zero]
    exact sum_nonneg fun _ _ => ind₀ _
  exact he.trans ((sum_le_sum ha).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem disjoint_sum (hd : ∀ x, ∀ i ∈ s, f i x → ∀ j ∈ s, f j x → i = j)
    (hp : ∀ x, ∀ i ∈ s, f i x → p x) :
    ∑ i ∈ s, μ.pr (f i) ≤ μ.pr p := by
  simp only [pr]
  rw [← μ.sum s (fun x i => ind (f i x))]
  apply μ.mono
  intro x
  by_cases h : ∃ i ∈ s, f i x
  · obtain ⟨i,hi,hx⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => no (fun hh => hji (hd x j hj hh i hi hx))),
      yes hx,yes (hp x i hi hx)]
  push Not at h
  rw [sum_eq_zero (fun i hi => no (h i hi))]
  exact ind₀ _

theorem separated (ha : ∀ i ∈ s, a ≤ μ.pr (f i)) (hb : 0 ≤ b)
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.pr (fun x => f i x ∧ f j x) ≤ b)
    (hp : ∀ x, ∀ i ∈ s, f i x → p x) :
    s.card * (a-s.card*b) ≤ μ.pr p := by
  let g := fun i x => f i x ∧ ∀ j ∈ s, i ≠ j → ¬ f j x
  refine le_trans ?_ (μ.disjoint_sum s g ?_ (fun x i h h' => hp x i h h'.1))
  · rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i h
    let q := fun x => ∃ j ∈ s, i ≠ j ∧ f i x ∧ f j x
    have hl : μ.pr (f i) ≤ μ.pr (g i) + μ.pr q := by
      refine μ.cover fun x hx => or_iff_not_imp_right.mpr fun he =>
        ⟨hx,fun j hj hij h' => he ⟨j,hj,hij,hx,h'⟩⟩
    have hu : μ.pr q ≤ s.card*b := by
      apply μ.all_le s (fun j x => i ≠ j ∧ f i x ∧ f j x) (fun _ => id)
      intro j hj
      by_cases he : i = j
      · rw [μ.never _ (fun _ h' => h'.1 he)];exact hb
      exact (μ.incl (fun _ h' => h'.2)).trans (hi i h j hj he)
    exact sub_le_iff_le_add.mpr ((ha i h).trans (hl.trans (add_le_add_right hu _)))
  exact fun _ i _ h j hj h' => by_contra fun hne => h.2 j hj hne h'.1

end Chance
end Competing
