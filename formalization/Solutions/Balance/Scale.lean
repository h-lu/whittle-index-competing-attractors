module
public import Solutions.Timing.Control
public import Solutions.Timing.Tail
public import Solutions.Timing.Log

/-! Stage-square error bounds, including the tolerance used for reconstructing the state at interior dates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing

namespace Balance
open Timing
variable {r N : ℕ} {K c ε x f p u V A B T S U M D L H e y : ℝ}

theorem fee_le (hk : 0 ≤ K) (N : ℕ) : fee K N ≤ 1 := by
  rw [fee,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sq_nonneg _)

theorem fee_zero (hk : 0 < K) : Tendsto (fee K) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => K*((stage N:ℝ)+3)^2) atTop atTop :=
    Tendsto.const_mul_atTop hk (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) |>.comp
      (show Tendsto (fun N => (stage N:ℝ)+3) atTop atTop from tendsto_atTop_mono
        (fun _ => le_add_of_nonneg_right (by norm_num)) (tendsto_natCast_atTop_atTop.comp stage_limit)))
  change Tendsto (fun N => fee K N) atTop (𝓝 0)
  simpa only [fee,neg_mul,comp_def] using tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

theorem scaled_inv (hk : 0 < K) (he : 0 < ε) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N:ℝ)⁻¹ ≤ ε * fee K N := by
  filter_upwards [absorb hk (lt_of_lt_of_le zero_lt_one (le_max_left 1 (c/ε)))]
    with N hn
  rw [div_eq_mul_inv] at hn
  rw [← div_le_iff₀' he,mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn

theorem below_fee (hr : 1 ≤ r) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, 1 / (2:ℝ)^Timing.horizon r (index r N) ≤ fee K N := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [uniform hr hl one_pos K 0] with N hn
  let k := index r N
  have hh : (root k)^2 ≤ Timing.horizon r k :=
    (root_bounds k).1.trans ((Nat.sqrt_le_self k).trans (show k ≤ Timing.horizon r k by unfold Timing.horizon;omega))
  simp only [zero_mul,add_zero,div_le_one (exp_pos _),exp_le_exp] at hn
  have hs : K*((stage N:ℝ)+3)^2 ≤ (Timing.horizon r k:ℝ)*log 2 := by
    rw [mul_comm _ (log 2)]
    exact hn.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hl.le)
  rw [fee,neg_mul,exp_neg,one_div]
  refine (inv_le_inv₀ (by positivity) (exp_pos _)).mpr ?_
  exact (exp_monotone hs).trans_eq (by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)])

theorem scaled_error (hr : 8 ≤ r) (K : ℝ) (he : 0 < ε) (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, c * error N (index r N) ≤ ε * fee K N := by
  have hr' : 1 ≤ r := by omega
  filter_upwards [eventually_gt_atTop 0,(index_large hr').eventually (eventually_ge_atTop 1),
    below_fee hr' K,beats hr' le_rfl (by rw [mul_one];exact pow_le_pow_right₀ (by norm_num) hr :
      (2*(1:ℝ))^8 ≤ clock r) 1 (c/ε)] with N hN hκ hf hb
  simp only [one_pow,pow_one,mul_one] at hb
  rw [← div_le_iff₀' he,mul_div_right_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (magnitudes hr' hN hκ).1 (div_nonneg hc he.le))
    ((mul_assoc ..).symm.le.trans (hb.trans hf))

theorem prefix_cost (hx : 0 < x) (hy : 0 < y) (hr : y ≤ x^2)
    (hh : x*(V/y) ≤ H) (hH : 0 ≤ H) (hs : H ≤ S) (hu : U ≤ 2*V) :
    U ≤ 2*S*x := by
  rw [← mul_div_assoc,div_le_iff₀ hy] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left hr hH)
  have h₂ : V ≤ H*x := le_of_mul_le_mul_left (by linarith only [h₁]) hx
  linarith only [hu,h₂,mul_le_mul_of_nonneg_right hs hx.le]

theorem detection (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hl : y ≤ L)
    (hp : p ≤ y*(x+4*x^2)+2*x^2) :
    p ≤ (5*L+2)*x := by
  have h1 : x^2 ≤ x := pow_le_of_le_one hx hx' (by decide)
  have h2 := mul_le_mul_of_nonneg_left h1 hy
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hl hx,hp]

theorem costs (hx : 0 ≤ x) (hx' : x ≤ 1) (hs : 0 ≤ S) (ht : T ≤ S)
    (hu : U ≤ 2*S*x) (hm : 0 ≤ M) (hb : 0 ≤ B) (hp : 0 ≤ p) (hL : p ≤ L*x) :
    (S+T)*(M*p) + (U*M + S*(D*e + M*(p+(B*x^2 + f)+f))) ≤
      S*((M*(3*L+2+B))*x + D*e + (2*M)*f) := by
  have h1 : x^2 ≤ x := pow_le_of_le_one hx hx' (by decide)
  have h2 := mul_le_mul_of_nonneg_left h1 hb
  have h3 := mul_le_mul_of_nonneg_right ht (mul_nonneg hm hp)
  have h4 := mul_le_mul_of_nonneg_right hu hm
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hm)
  have h6 := mul_le_mul_of_nonneg_left hL (mul_nonneg hs hm)
  linarith only [h3,h4,h5,h6]

theorem discount (hk : 0 < K) (he : 0 < ε) (A : ℝ) (hD : 0 ≤ D)
    (hm : 0 < M) (hr : 8 ≤ r) :
    ∀ᶠ N in atTop, ∀ f : ℝ, f ≤ (ε/3/(2*M))*fee K N →
    A*(N:ℝ)⁻¹ + D*error N (index r N) + (2*M)*f ≤ ε*fee K N := by
  have h := show 0 < ε/3 by positivity
  filter_upwards [scaled_inv hk h A,scaled_error hr K h hD] with N hn hv f hf
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hf
  linarith

end Balance
end Competing
