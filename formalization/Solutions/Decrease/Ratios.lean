module
public import Solutions.Decrease.Wait
public import Solutions.Capacity.Absorb

/-! Pass from the trial horizon to raw width divided by detection probability, with at most a linear factor in population. Compare equal population sizes and absorb this factor into half of a strict exponential separation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
open Balance
namespace Decrease

open Candidate
variable {x y a s H T M K V N c p q ε e A B W U : ℝ}

theorem compare (hN : 0 < N) (hx : x = N⁻¹) (hu : x ≤ 1)
    (hh : a ≤ H) (hc : x*T ≤ H) (hd : H ≤ (x+3*x^2)*T)
    (ht : 0 < T) (he : 0 < e) (hl : (a+H)*e ≤ 2*((1+K)*M))
    (hw : x*M ≤ 12*(a+H)) (ha : 0 ≤ a) :
    T ≤ (2*(1+K)/e)*N*M ∧ M ≤ 96*T := by
  have hp : 0 < x := by rw [hx];positivity
  have hv := mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le hu (by decide : (2:ℕ) ≠ 0)) ht.le
  constructor
  · have h1 := mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_left ha)) he.le
    apply le_of_mul_le_mul_left _ hp
    rw [show x*(2*(1+K)/e*N*M) = (2*(1+K)/e)*M by rw [hx];field_simp]
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    linarith only [h1,hl]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hw,hh,hd,hv]

theorem separate (hT : T ≤ A*N*M) (hV : V ≤ 96*U)
    (hp : 0 < p) (hq : 0 < q) (hW : 0 ≤ W)
    (hh : p ≤ q*x) (hx : 0 ≤ x) (ht : T = W/p) (hu : U = W/q)
    (hM : 0 ≤ M) (hN : 96*A*x*N ≤ y) :
    V ≤ M*y := by
  have hs : U ≤ T*x := by
    rw [ht,hu,div_mul_eq_mul_div,div_le_div_iff₀ hq hp]
    linarith only [mul_le_mul_of_nonneg_left hh hW]
  have h1 := mul_le_mul_of_nonneg_right hT hx
  linarith only [hV,hs,h1,mul_le_mul_of_nonneg_left hN hM]

theorem absorb {c : ℝ} (S : Set ℝ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ b in budgets S, 96*A*b.decay c*b.N ≤ b.decay (c/2) := by
  filter_upwards [budgets.poly S (half_pos hc) (96*A) (by positivity) one_pos 1] with b hb
  rw [pow_one] at hb
  have hv := mul_le_mul_of_nonneg_right hb (b.decay_pos (c/2)).le
  rw [one_mul] at hv
  rw [show b.decay c = b.decay (c/2)*b.decay (c/2) by rw [← b.decay_add,add_halves]]
  linarith only [hv]

theorem log_compare {b : Budget} (hM : 0 < M) (hV : 0 < V) (hv : V ≤ M*b.decay c) :
    c ≤ log M / b.N - log V / b.N := by
  have h₁ := log_le_log hV hv
  rw [log_mul hM.ne' (b.decay_pos _).ne',Budget.decay,log_exp] at h₁
  rw [← sub_div,le_div_iff₀ b.N_real]
  linarith only [h₁]

end Decrease
end Competing
