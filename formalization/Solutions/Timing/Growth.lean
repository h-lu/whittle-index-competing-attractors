module
public import Solutions.Timing.Grid

/-! The fourth-root innovation scale, the square-root comparison window and the program stage are separated uniformly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Timing
variable {N r k n i j t a b c : ℕ} {C D : ℝ}

theorem half_bounds (k : ℕ) : half k ^ 2 ≤ k ∧ k < (half k+1)^2 :=
  ⟨Nat.sqrt_le' k,Nat.lt_succ_sqrt' k⟩

theorem root_bounds (k : ℕ) : root k ^ 2 ≤ half k ∧ half k < (root k+1)^2 :=
  half_bounds _

theorem fourth (k : ℕ) : root k ^ 4 ≤ k ∧ k < (root k + 1)^4 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul]
  exact ⟨(Nat.pow_le_pow_left (root_bounds k).1 _).trans (half_bounds k).1,
    (half_bounds k).2.trans_le (Nat.pow_le_pow_left (root_bounds k).2 _)⟩

theorem window_size (c : ℕ) : ∀ᶠ k in atTop, c * half k ≤ k := by
  filter_upwards [half_large.eventually (eventually_ge_atTop c)] with k hk
  exact (Nat.mul_le_mul_right _ hk).trans (Nat.sqrt_le _)

theorem power (a : ℕ) (C : ℝ) : ∀ᶠ k : ℕ in atTop, C*(k:ℝ)^a ≤ (2:ℝ)^half k := by
  filter_upwards [half_large.eventually (Calendar.Machine.poly_le_exp (2*a+1)),
    half_large.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C))] with k hp hc
  have hi : C ≤ ((half k+2:ℕ):ℝ) := hc.trans (by push_cast;linarith)
  have hu : (k:ℝ) ≤ ((half k+2:ℕ):ℝ)^2 := by exact_mod_cast
    ((half_bounds k).2.le.trans (Nat.pow_le_pow_left (by omega) _))
  refine le_trans ?_ (show (((half k+2)^(2*a+1):ℕ):ℝ) ≤ (2:ℝ)^half k by exact_mod_cast hp)
  rw [Nat.cast_pow,pow_succ',pow_mul]
  exact mul_le_mul hi (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) (by positivity) (by positivity)

theorem power_root (a : ℕ) (C : ℝ) : ∀ᶠ k : ℕ in atTop, C*(k:ℝ)^a ≤ (2:ℝ)^root k := by
  filter_upwards [root_large.eventually (Calendar.Machine.poly_le_exp (4*a+1)),
    root_large.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C))] with k hp hc
  have hi : C ≤ ((root k+2:ℕ):ℝ) := hc.trans (by push_cast;linarith)
  have hu : (k:ℝ) ≤ ((root k+2:ℕ):ℝ)^4 := by exact_mod_cast
    ((fourth k).2.le.trans (Nat.pow_le_pow_left (by omega) _))
  refine le_trans ?_ (show (((root k+2)^(4*a+1):ℕ):ℝ) ≤ (2:ℝ)^root k by exact_mod_cast hp)
  rw [Nat.cast_pow,pow_succ',pow_mul]
  exact mul_le_mul hi (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _) (by positivity) (by positivity)

theorem sqrt_bounds (k : ℕ) : (half k:ℝ) ≤ √k ∧ √k < (half k:ℝ)+1 :=
  ⟨(le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast (half_bounds k).1),
    (sqrt_lt' (by positivity)).mpr (by exact_mod_cast (half_bounds k).2)⟩

theorem tiny (hr : 1 ≤ r) (C : ℝ) :
    ∀ᶠ N in atTop, C * ((stage N:ℝ)+3) ≤ root (index r N) := by
  filter_upwards [stage_power hr 8,
    (stage_limit.comp tendsto_id).eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C))] with N hu hn
  have he : (stage N+3)^2 ≤ root (index r N) := by
    rw [root,Nat.le_sqrt,Nat.le_sqrt];convert hu using 1;ring
  change C ≤ (stage N:ℝ) at hn
  exact (show C * ((stage N:ℝ)+3) ≤ ((stage N:ℝ)+3)^2 by nlinarith).trans (by exact_mod_cast he)

theorem small_root (C : ℝ) :
    ∀ᶠ k in atTop, C * root k ≤ √k := by
  filter_upwards [root_large.eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C))] with k hk
  exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans
    ((show (root k:ℝ)*root k ≤ half k by exact_mod_cast Nat.sqrt_le _).trans (sqrt_bounds k).1)

end Timing
end Competing
