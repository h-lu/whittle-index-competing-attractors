module
public import Solutions.Timing.Growth

/-! A uniform bound absorbing both the path-density price and a linear number of innovation tails on the comparison horizon. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

theorem stage_square (hr : 1 ≤ r) :
    ∀ᶠ N in atTop, ((stage N:ℝ)+3)^2 ≤ root (index r N) := by
  filter_upwards [stage_power hr 8] with N hu
  have he : (stage N+3)^2 ≤ root (index r N) := by
    rw [root,Nat.le_sqrt,Nat.le_sqrt];convert hu using 1;ring
  exact_mod_cast he

theorem uniform (hr : 1 ≤ r) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (C D : ℝ) :
    ∀ᶠ N in atTop, let k := index r N
                   (exp (C*((stage N:ℝ)+3)^2) + D*k)/exp (p*(root k:ℝ)^2) ≤ q := by
  let E := max C 1
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have h₁ : Tendsto (fun i : ℕ => exp (E*i)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hE)
  have h₂ : log 2 ≤ E := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (by unfold E;linarith [le_max_right C 1])
  have hk := root_large.comp (index_large hr)
  filter_upwards [stage_square hr,(index_large hr).eventually (power_root 1 D),
    hk.eventually (h₁.eventually (eventually_ge_atTop (2/q))),
    hk.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*E/p)))] with N hs hd hu hv
  let k := index r N
  let s := (root k:ℝ)
  change 2/q ≤ exp (E*s) at hu
  change 2*E/p ≤ s at hv
  have h₃ : exp (C*((stage N:ℝ)+3)^2) ≤ exp (E*s) :=
    exp_monotone (mul_le_mul (le_max_left ..) hs (sq_nonneg _) hE.le)
  have h₄ : D*k ≤ exp (E*s) := by
    rw [pow_one] at hd
    refine hd.trans ?_
    rw [← exp_log (show (0:ℝ) < 2 by norm_num),← exp_nat_mul,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have h₅ : exp (E*s)*exp (E*s) ≤ exp (p*s^2) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hv) (by unfold s;positivity : 0 ≤ s)]
  dsimp only
  rw [div_le_iff₀ (exp_pos _)]
  exact (add_le_add h₃ h₄).trans (le_trans
    (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp hu) (exp_pos (E*s)).le])
    (mul_le_mul_of_nonneg_left h₅ hq.le))

theorem exponent (hN : 0 < N) (p : ℝ) (k : ℕ) :
    p*N*(error N k)^2 = p*(root k:ℝ)^2 := by
  rw [error,σ,mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  have hp : (N:ℝ) ≠ 0 := by positivity
  field_simp

end Timing
end Competing
