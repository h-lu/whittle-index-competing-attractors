module
public import Solutions.Capacity.Neighborhood

/-! Under the permanent swap, every coordinate through the first
shortage state keeps its priority. Quantitative tracking is valid even
away from this region. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset Function
open scoped Classical
namespace Competing
open Support Candidate
variable {d : ℕ} {C : Construction d} {D : Arm d} {b : Budget} {q e : ℝ} {x y : V d}
  {i j : State d} {r : State d → ℕ}

theorem Construction.permanent_order (ha : C.adjacent) (hi : i ≤ C.C₁) :
    C.permanentRank i = i.val := by
  have h1 := hi.trans_lt (Competing.adjacent ha.2.1)
  have h2 := h1.trans (Competing.adjacent ha.2.2)
  rw [permanentRank,swapRank,Equiv.swap_apply_of_ne_of_ne h1.ne h2.ne]

theorem Construction.permanent_after (ha : C.adjacent) (hi : C.C₁ < i) :
    C.C₁.val < C.permanentRank i := by
  rw [permanentRank,swapRank]
  by_cases he : i = C.C₂
  · rw [he,Equiv.swap_apply_left]
    exact (Competing.adjacent ha.2.1).trans (Competing.adjacent ha.2.2)
  by_cases he' : i = C.low
  · rw [he',Equiv.swap_apply_right]
    exact Competing.adjacent ha.2.1
  rw [Equiv.swap_apply_of_ne_of_ne he he']
  exact hi

theorem Capacity.Fits.permanent (h : Fits C q x) (ha : C.adjacent) (i : State d) :
    ranked C.permanentRank q x i = Arm.allocation q x i := by
  by_cases hi : i ≤ C.C₁
  · have hh : univ.filter (fun k => C.permanentRank k < C.permanentRank i) = Iio i := by
      ext k
      rw [mem_filter,mem_Iio,Construction.permanent_order ha hi,and_iff_right (mem_univ _)]
      by_cases hk : k ≤ C.C₁
      · rw [Construction.permanent_order ha hk];rfl
      have hv := lt_of_not_ge hk
      exact iff_of_false (not_lt_of_ge (le_trans hi (Construction.permanent_after ha hv).le))
        (not_lt_of_ge (hi.trans hv.le))
    rw [ranked,hh];rfl
  have hv := lt_of_not_ge hi
  have hh : Iic C.C₁ ⊆ univ.filter (fun k => C.permanentRank k < C.permanentRank i) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Construction.permanent_order ha (mem_Iic.mp hk)]
    exact lt_of_le_of_lt (Fin.le_def.mp (mem_Iic.mp hk)) (Construction.permanent_after ha hv)
  have hu := h.2.2.trans (sum_le_sum_of_subset_of_nonneg hh (fun k _ _ => h.1.1 k))
  rw [ranked,Arm.empty_of_le h.1 (h.2.2.trans (h.1.through_le hv)),max_eq_right
    (sub_nonpos.mpr hu),min_eq_right (h.1.1 i)]

theorem Capacity.Fits.perm_counts {i : Cell d b} (h : Fits C b.alpha (Cell.pt i))
    (ha : C.adjacent) : C.rRule i = whittle i := by
  funext j
  have hv := h.permanent ha j
  rw [Cell.pt,ranked_counts,allocation_counts,div_left_inj₀ b.N_real.ne'] at hv
  exact Nat.cast_injective (R := ℝ) hv

theorem ranked_lip (r : State d → ℕ) (q : ℝ) (x y : V d) (i : State d) :
    |ranked r q x i - ranked r q y i| ≤ (d+1) * ‖x-y‖ := by
  let s := univ.filter (fun k => r k < r i)
  have hv := abs_max_sub_max_le_abs (q-∑ k ∈ s,x k) (q-∑ k ∈ s,y k) 0
  rw [sub_sub_sub_cancel_left,abs_sub_comm (∑ k ∈ s,y k)] at hv
  have hh : |x i-y i| ≤ ‖x-y‖ := abs_coord (x-y) i
  refine (min_dist ..).trans ?_
  unfold s at *
  linarith [sum_diff_le x y (univ.filter (fun k => r k < r i))]

theorem Arm.rank_lip (hD : D.Stochastic) (r : State d → ℕ) (q : ℝ) (x y : V d) :
    tv (D.rankedMean r q x) (D.rankedMean r q y) ≤ flowL d * tv x y := by
  have hh : ‖D.rankedMean r q x - D.rankedMean r q y‖ ≤
      d * (2*(d+2:ℝ)*‖x-y‖) := by
    simp only [rankedMean,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2*(d+2:ℝ)*‖x-y‖)
      (fun i _ => ?_)).trans_eq (by simp))
    rw [add_sub_add_comm,← sub_smul,← sub_smul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,norm_eq_abs,norm_eq_abs]
    have hu (z : ℝ) (a : Bool) : |z| * ‖D.row i a‖ ≤ |z| :=
      mul_le_of_le_one_right (abs_nonneg _) (hD.2 i a).norm_le
    refine (add_le_add (hu _ _) (hu _ _)).trans ?_
    rw [sub_sub_sub_comm]
    have ht : |x i-y i| ≤ ‖x-y‖ := abs_coord (x-y) i
    linarith [abs_sub (x i-y i) (ranked r q x i-ranked r q y i),ranked_lip r q x y i,norm_nonneg (x-y)]
  have hv := (tv_le_norm ..).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_left (tv_norm x y)
    (by positivity : (0:ℝ) ≤ d*(d*(2*(d+2:ℝ))))
  unfold flowL
  push_cast
  linarith [tv_nonneg x y]

end Competing
