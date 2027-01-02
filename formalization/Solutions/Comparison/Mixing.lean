module
public import Solutions.Finite

/-! A common minorization for all stationary single-arm randomizations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace FinChain

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem powers_total (Q : FinChain X) (n : ℕ) (i : X) :
    ∑ j, (Q.mat^n) i j = 1 := by simpa using Q.powers_const n 1 i

theorem powers_le_one (Q : FinChain X) (n : ℕ) (i j : X) :
    (Q.mat^n) i j ≤ 1 :=
  (single_le_sum (f := (Q.mat^n) i) (fun _ _ => Q.powers_nonneg ..) (mem_univ j)).trans_eq
    (Q.powers_total n i)

theorem powers_compare {Q R : FinChain X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, c * Q.P i j ≤ R.P i j) (n : ℕ) (i j : X) :
    c^n * (Q.mat^n) i j ≤ (R.mat^n) i j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' c, pow_succ' Q.mat, pow_succ' R.mat, Matrix.mul_apply, Matrix.mul_apply,
      mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul (h i k) (ih k) (mul_nonneg (pow_nonneg hc _) (Q.powers_nonneg ..))
      (R.nonneg ..)

end FinChain

open Support
namespace Arm
variable {d : ℕ} {D : Arm d}

theorem common_power (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ H : ℕ, 0 < H ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (σ : OneRule d) (i j : State d), ε ≤ ((mixed hD σ).mat ^ H) i j := by
  have : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  choose n hn hp using (show ∀ f : Rule d, ∃ k, 0 < k ∧
    ∀ i j, 0 < ((single hD f).mat ^ (k : ℕ)) i j from hR.positive hD)
  obtain ⟨g,_,hg⟩ := exists_max_image univ n univ_nonempty
  have pos (f : Rule d) : ∀ i j, 0 < ((single hD f).mat ^ n g) i j := by
    have hf := hg f (mem_univ _)
    exact Nat.le_induction (motive := fun k _ =>
      ∀ i j, 0 < ((single hD f).mat ^ k) i j) (hp f)
      (fun _ _ h => (single hD f).positive_succ h) _ hf
  let m := fun a : Rule d × State d × State d =>
    ((single hD a.1).mat ^ n g) a.2.1 a.2.2
  obtain ⟨p,_,hmin⟩ := exists_min_image univ m univ_nonempty
  refine ⟨n g,hn g,(1/2 : ℝ) ^ n g * m p, mul_pos (by positivity) (pos ..),
    fun σ i j => ?_⟩
  have sel (i) : ∃ a, 1/2 ≤ (σ i a).toReal := by
    have ht := pmf_total (σ i)
    rw [Fintype.sum_bool] at ht
    by_cases h : 1/2 ≤ (σ i true).toReal
    · exact ⟨_,h⟩
    · exact ⟨false,by linarith⟩
  choose f hf using sel
  refine (mul_le_mul_of_nonneg_left (hmin (f,i,j) (mem_univ _)) (by positivity)).trans ?_
  apply FinChain.powers_compare (Q := single hD f) (R := mixed hD σ) (by norm_num)
  intro u v
  exact (mul_le_mul_of_nonneg_right (hf u) (hD.nonneg (f u) u v)).trans
    (single_le_sum (f := fun a => (σ u a).toReal * D.P a u v)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hD.nonneg ..)) (mem_univ (f u)))

end Arm
end Competing
