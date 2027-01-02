module
public import Solutions.Find.Land

/-! Explicit perturbation estimates for both allocations and
the sequence of post-intervention states. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory


open Support Real
variable {d : ℕ} {D : Arm d} {q q' s : ℝ} {x y : V d} {r : State d → ℕ} {i : State d}

theorem ranked_shift (r : State d → ℕ) (q q' : ℝ) (y : V d) (i : State d) :
    |ranked r q y i - ranked r q' y i| ≤ |q-q'| := by
  refine (min_dist ..).trans ?_
  simpa using abs_max_sub_max_le_abs (q-∑ k ∈ univ.filter (fun k => r k < r i), y k)
    (q'-∑ k ∈ univ.filter (fun k => r k < r i), y k) 0

theorem ranked_bound (hx : tv x y ≤ s) (hq : |q-q'| ≤ s) (r : State d → ℕ) (i) :
    |ranked r q x i - ranked r q' y i| ≤ (2*d+3)*s := by
  refine (abs_sub_le _ (ranked r q y i) _).trans ?_
  have hh := mul_le_mul_of_nonneg_left (tv_norm x y) (by positivity : (0:ℝ) ≤ d+1)
  linarith [ranked_lip r q x y i,ranked_shift r q q' y i,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d)]

theorem Arm.rank_bound (h : D.Stochastic) (hx : tv x y ≤ s) (hq : |q-q'| ≤ s) (r) :
    tv (D.rankedMean r q x) (D.rankedMean r q' y) ≤ gain d*s := by
  have hh : ‖D.rankedMean r q x - D.rankedMean r q' y‖ ≤
      d * ((4*d+8:ℝ)*s) := by
    simp only [rankedMean,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (4*d+8:ℝ)*s)
      (fun i _ => ?_)).trans_eq (by simp))
    rw [add_sub_add_comm,← sub_smul,← sub_smul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,norm_eq_abs,norm_eq_abs]
    have hu (z : ℝ) (a : Bool) : |z| * ‖D.row i a‖ ≤ |z| :=
      mul_le_of_le_one_right (abs_nonneg _) (h.2 i a).norm_le
    refine (add_le_add (hu _ _) (hu _ _)).trans ?_
    rw [sub_sub_sub_comm]
    linarith [abs_sub (x i-y i) (ranked r q x i-ranked r q' y i),
      ranked_bound hx hq r i,tv_coord x y i]
  have hv := (tv_le_norm ..).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have hs := (tv_nonneg ..).trans hx
  unfold gain flowL
  push_cast
  linarith [show 0 ≤ (d:ℝ)*d*d*s by positivity,show 0 ≤ (d:ℝ)*d*s by positivity]

namespace Calendar.Kick

theorem change_bound (hx : tv x y ≤ s) (hq : |q-q'| ≤ s) (r : State d → ℕ) (i) :
    change r i q' y ≤ change r i q x + (4*d+6)*s := by
  unfold change
  have hh := mul_le_mul_of_nonneg_left (tv_norm x y) (by positivity : (0:ℝ) ≤ d+1)
  have hl := abs_sub_le (ranked r q' y i) (ranked r q x i) (Arm.allocation q' y i)
  rw [abs_sub_comm (ranked r q' y i) (ranked r q x i)] at hl
  linarith [abs_sub_le (ranked r q x i) (Arm.allocation q x i) (Arm.allocation q' y i),
    Arm.allocation_diff q q' x y i,ranked_bound hx hq r i,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d)]

theorem post_bound (h : D.Stochastic) (hx : tv x y ≤ s) (hq : |q-q'| ≤ s) (r)
    {j k : ℕ} (hj : j ≤ k) :
    tv (post D r q x j) (post D r q' y j) ≤ (gain d:ℝ)^(k+1)*s := by
  have ht : |q-q'| ≤ (gain d:ℝ)*s :=
    hq.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hq) (gain_one _))
  rw [pow_succ,mul_assoc]
  exact Arm.propagate_le h (Arm.rank_bound h hx hq r) ht hj

end Calendar.Kick
end Competing
