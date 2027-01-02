module
public import Solutions.Detector.Phase

/-! On the detecting residues, only the direct same-marker edge
survives. This includes all the balancing lags of every sender. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}

theorem sample_pad (w : Fin n → ℚ) (i : Fin n) {k : Step n} (hk : k ∈ pads n) :
    sampleAt w (stamp i+ticks k) = 0 := by
  by_contra hh
  obtain ⟨j,hj,_⟩ := sample_nonzero hh
  obtain ⟨u,_,rfl⟩ := mem_image.mp hk
  rw [extra_ticks] at hj
  exact (spare_blank u).excludes i.succ j.succ (hj.of_mul_left 2 (n := half n))

theorem edge_sample (w : Fin n → ℚ) (i : Fin n) (j : Label n) (d) :
    sampleAt w (stamp i + ticks (wire i (j,d))) =
      if d then 0 else Fin.cases 0 w j := by
  rw [stamp,wire,edge_ticks,shift]
  cases d with
  | true =>
    simp only [lift,ite_true]
    by_contra h
    obtain ⟨k,hk,_⟩ := sample_nonzero h
    have hh : half n + slot j ≡ stamp k [MOD period n] := by
      rw [Nat.ModEq,add_assoc,Nat.add_mod_left] at hk
      exact hk
    have he := hh.eq_of_lt_of_lt
      (show half n + slot j < period n by unfold period;have := slot_lt j;omega) (phase_lt _)
    unfold stamp at he;have := slot_lt k.succ;omega
  | false =>
    simp only [lift,Bool.false_eq_true,ite_false,add_zero]
    rw [sample_mod w _ (slot j) (by simp [Nat.ModEq])]
    cases j using Fin.cases with
    | zero =>
      simp only [slot_zero,Fin.cases_zero]
      by_contra h
      obtain ⟨k,hk,_⟩ := sample_nonzero h
      exact (slot_pos k).ne (hk.eq_of_lt_of_lt (length_pos _) (phase_lt k))
    | succ j => exact sample_phase w j

theorem sampled_slope (W : Network n) (w : Fin n → ℚ) (i : Fin n) :
    (∑ k : Step n, sampleAt w (stamp i + ticks k) * W.slope i k) =
      ∑ j, w j * W i (j.succ,false) := by
  have ht (k : Step n) : sampleAt w (stamp i+ticks k) *
      (if k ∈ pads n then W.share i else 0) = 0 := by
    split
    next h => rw [sample_pad _ _ h,zero_mul]
    rw [mul_zero]
  simp only [Network.slope,mul_add,ht,add_zero,Network.direct,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fintype.sum_bool,edge_sample]
  simp

theorem hit {W : Network n} (h : W.Valid) (w : Fin n → ℚ) (i : Fin n) (k)
    (hk : sampleAt w (stamp i+ticks k) ≠ 0) (hg : W.slope i k ≠ 0) :
    ∃ j, w j ≠ 0 ∧ W i (j.succ,false) ≠ 0 := by
  rcases h.support i k hg with hp|⟨⟨j,d⟩,_,rfl,hj⟩
  · exact (hk (sample_pad w i hp)).elim
  rw [edge_sample] at hk
  cases d
  · cases j using Fin.cases with
    | zero => simp at hk
    | succ j => exact ⟨j,hk,hj⟩
  simp at hk

end Competing.Calendar
