module
public import Solutions.Timing.Growth
public import Solutions.Fixed.Gains

/-! Power-of-two comparisons with explicit slack for the computing phase and latch feedback. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

def clock (r : ℕ) := (2:ℝ)^r
def latch (r : ℕ) := (2:ℝ)^(2*r*(r+1))

theorem clock_one (r) : 1 ≤ clock r := one_le_pow₀ (by norm_num)
theorem latch_one (r) : 1 ≤ latch r := one_le_pow₀ (by norm_num)
theorem clock_pos (r) : 0 < clock r := zero_lt_one.trans_le (clock_one _)
theorem latch_pos (r) : 0 < latch r := zero_lt_one.trans_le (latch_one _)
theorem latch_large (hr : 1 ≤ r) : 2 ≤ latch r :=
  le_self_pow₀ (by norm_num) (by positivity)

theorem clock_eq (r k : ℕ) :
    (2 * clock r)^onset r k = (2:ℝ)^(unit r*k) := by
  rw [clock,← pow_succ',← pow_mul,show (r+1)*onset r k = unit r*k by unfold unit onset;ring]

theorem latch_eq (r k : ℕ) : latch r ^ (4*k) = (2:ℝ)^(unit r*k) := by
  rw [latch,← pow_mul,show 2*r*(r+1)*(4*k) = unit r*k by unfold unit;ring]

theorem late (hr : 1 ≤ r) (hk : 4 ≤ index r N) (hN : 0 < N) :
    1 ≤ σ N * latch r ^ (5*index r N) := by
  rw [σ,inv_mul_eq_div,one_le_div (by positivity)]
  refine (compare hr hN).2.le.trans ?_
  rw [← latch_eq]
  exact pow_le_pow_right₀ (latch_one r) (by omega)

theorem discount {D : ℝ} (hr : 1 ≤ r) (hd : 1 ≤ D) (he : (2*D)^8 ≤ clock r) (k : ℕ) :
    2^k * (2*D)^horizon r k ≤ (2:ℝ)^(unit r*k) := by
  rw [show horizon r k = 8*((r+1)*k) by unfold horizon onset;ring,pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he ((r+1)*k)) (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
  rw [clock,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have ht : 1+r*(r+1) ≤ unit r := by unfold unit;nlinarith
  exact le_trans (by ring_nf;exact le_rfl) (Nat.mul_le_mul_right k ht)

theorem room (hr : 1 ≤ r) (hk : 0 < N) (ha : a ≤ index r N)
    (h : D ≤ (2:ℝ)^a) : σ N * D ≤ 1 := by
  rw [σ,inv_mul_eq_div,div_le_one (by positivity)]
  exact h.trans ((pow_le_pow_right₀ (by norm_num)
    (ha.trans (Nat.le_mul_of_pos_left _ (unit_pos hr)))).trans (compare hr hk).1)

theorem beats (hr : 1 ≤ r) (hd : 1 ≤ D) (he : (2*D)^8 ≤ clock r) (a : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, let k := index r N
                   C * k^a * σ N * D^horizon r k ≤ 1 / 2^horizon r k := by
  filter_upwards [(index_large hr).eventually (power a C),eventually_gt_atTop 0] with N hp hn
  let k := index r N
  dsimp only
  have ht : C*(k:ℝ)^a * (2*D)^horizon r k ≤ √N :=
    (mul_le_mul_of_nonneg_right (hp.trans (pow_le_pow_right₀ (by norm_num)
      (show half k ≤ k from Nat.sqrt_le_self k))) (by positivity)).trans
        ((discount hr hd he k).trans (compare hr hn).1)
  rw [σ,le_div_iff₀ (by positivity)]
  rw [mul_pow] at ht
  change C * (k:ℝ)^a * (√N)⁻¹ * _ * _ ≤ _
  rw [show C * (k:ℝ)^a * (√N)⁻¹ * D^horizon r k * 2^horizon r k =
    C*(k:ℝ)^a*(2^horizon r k * D^horizon r k)/√N by ring]
  exact (div_le_one (by positivity)).mpr ht

theorem through (hr : 1 ≤ r) (a b : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, let k := index r N
                   C * k^a * σ N * latch r ^ (b * half k) ≤ 1 := by
  filter_upwards [(index_large hr).eventually (power a C),eventually_gt_atTop 0,
    (index_large hr).eventually (window_size (1+2*r*(r+1)*b))] with N hp hn hw
  let k := index r N
  dsimp only
  rw [mul_right_comm _ (σ N),mul_comm _ (σ N)]
  refine room hr hn hw ?_
  rw [latch,← pow_mul,add_mul,one_mul,mul_assoc (2*r*(r+1)),pow_add]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

end Timing
end Competing
