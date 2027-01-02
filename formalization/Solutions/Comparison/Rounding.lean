module
public import Solutions.Finite

/-! Round down both action columns on the matched mass, then fill to the exact quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Comparison
open Support
variable {d : ℕ} {b : Budget} {D : Arm d}

theorem fill {I : Type*} [Fintype I] (lo hi : I → ℕ) (h : ∀ i, lo i ≤ hi i)
    (K : ℕ) (hl : ∑ i, lo i ≤ K) (hu : K ≤ ∑ i, hi i) :
    ∃ f : I → ℕ, (∀ i, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i, f i = K := by
  induction K, hl using Nat.le_induction with
  | base => exact ⟨lo,fun i => ⟨le_rfl,h i⟩,rfl⟩
  | succ K _ ih =>
    obtain ⟨f,hf,ht⟩ := ih (Nat.le_of_succ_le hu)
    obtain ⟨i,_,hi'⟩ := exists_lt_of_sum_lt (show ∑ j, f j < ∑ j, hi j from ht ▸ hu)
    refine ⟨fun j => f j + if j = i then 1 else 0,fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst j
        exact ⟨(hf i).1.trans (Nat.le_add_right _ _),by simpa using hi'⟩
      · simpa [hj] using hf j
    · simp [sum_add_distrib,ht]

theorem fill_columns {m : Counts d} (hm : ValidCounts b m)
    (n : State d → Bool → ℕ) (hl : ∀ i, ∑ a, n i a ≤ m i)
    (ha : ∑ i, n i true ≤ b.K) (hp : (∑ i, n i false) + b.K ≤ b.N) :
    ∃ l, Feasible b m l ∧ ∀ i a, n i a ≤ groupSize m l i a := by
  let hi := fun i => m i - n i false
  simp only [Fintype.sum_bool] at hl
  have hu : b.K ≤ ∑ i, hi i := by
    unfold hi
    rw [sum_tsub_distrib _ (fun i _ => by have := hl i; omega), show ∑ i, m i = b.N from hm]
    omega
  obtain ⟨l,gh,gt⟩ := fill (fun i => n i true) hi (fun i =>
    Nat.le_sub_of_add_le (hl i)) b.K ha hu
  refine ⟨l,⟨hm,fun i => (gh i).2.trans (Nat.sub_le ..),gt⟩,fun i a => ?_⟩
  cases a
  · have := (gh i).2
    have := hl i
    simp only [groupSize,Bool.false_eq_true,↓reduceIte]
    unfold hi at *
    omega
  · exact (gh i).1

def missing (w : Occupation d) (x : Pop d b) (i : State d) :=
  (∑ a, w i a) - min (∑ a, w i a) (proportions b (counts x) i)

theorem missing_nonneg (w : Occupation d) (x : Pop d b) (i : State d) :
    0 ≤ missing w x i := sub_nonneg.mpr (min_le_left ..)

theorem missing_zero {w : Occupation d} (hw : D.feasibleLP b.alpha w) (x : Pop d b) :
    ∃ i, missing w x i = 0 := by
  have hm := (counts_valid x).simplex.2
  have : Nonempty (State d) := ⟨x ⟨0,b.N_pos⟩⟩
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty
    (show (∑ i, ∑ a, w i a) ≤ ∑ i, proportions b (counts x) i from hw.2.2.1.trans_le hm.symm.le)
  exact ⟨i, sub_eq_zero.mpr (min_eq_left hi).symm⟩

theorem rounded {w : Occupation d} (hw : D.feasibleLP b.alpha w) {σ : OneRule d}
    (hσ : Implements w σ) (x : Pop d b) :
    ∃ u : Move b, ∀ i a, w i a - fraction b (counts x,activeCounts x u) i a ≤
      missing w x i * (σ i a).toReal + 1 / b.N := by
  let p := fun i => ∑ a, w i a
  let X := proportions b (counts x)
  let r := fun i => min (p i) (X i)
  let n := fun i a => ⌊(b.N : ℝ) * (r i * (σ i a).toReal)⌋₊
  have hN := b.N_real
  have hn (i a) : (n i a : ℝ) ≤ b.N * (r i * (σ i a).toReal) :=
    Nat.floor_le (mul_nonneg hN.le (mul_nonneg (le_min (sum_nonneg fun _ _ => hw.1 i _)
      ((counts_valid x).simplex.1 i)) ENNReal.toReal_nonneg))
  have hl (i) : ∑ a, n i a ≤ counts x i := by
    suffices h : (∑ a, (n i a : ℝ)) ≤ (counts x i : ℝ) by exact_mod_cast h
    refine (sum_le_sum fun a _ => hn i a).trans ?_
    rw [← mul_sum,← mul_sum,pmf_total,mul_one]
    exact (mul_le_mul_of_nonneg_left (min_le_right (p i) (X i)) hN.le).trans_eq
      (mul_div_cancel₀ _ hN.ne')
  have ht (a) : ∑ i, (n i a : ℝ) ≤ b.N * ∑ i, w i a := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => (hn i a).trans ?_
    rw [hσ i a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_left ..) ENNReal.toReal_nonneg) hN.le
  have ha : (b.N : ℝ) * ∑ i, w i true = b.K := by
    rw [hw.2.2.2,Budget.alpha,mul_div_cancel₀ _ hN.ne']
  have hp : (b.N : ℝ) * (∑ i, w i false) + b.K = b.N := by
    have ht := hw.2.2.1
    simp only [Fintype.sum_bool,sum_add_distrib] at ht
    rw [← ha,← mul_add,add_comm,ht,mul_one]
  obtain ⟨l,hf,hg⟩ := fill_columns (counts_valid x) n hl
    (by exact_mod_cast (ht true).trans_eq ha)
    (by exact_mod_cast (add_le_add (ht false) le_rfl).trans_eq hp)
  obtain ⟨u,hu⟩ := hf.lift
  refine ⟨u,fun i a => ?_⟩
  rw [hu]
  have h : r i * (σ i a).toReal ≤ fraction b (counts x,l) i a + 1 / b.N := by
    unfold fraction
    rw [← add_div,le_div_iff₀ hN,mul_comm]
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add (Nat.cast_le.mpr (hg i a)) le_rfl)
  change r i * _ ≤ _ at h
  change w i a - _ ≤ (p i - r i) * _ + _
  rw [hσ i a]
  unfold p
  linarith

end Competing.Comparison
