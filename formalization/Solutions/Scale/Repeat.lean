module
public import Solutions.Scale.Lower

/-! A number of independent trials with exponent strictly above their cost makes even exponentially many union bounds affordable. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

theorem Lower.missed (hf : Lower f c) (hu : ∀ᶠ N in atTop, f N ≤ 1)
    {j : ℕ → ℕ} (hj : Lower (fun N => (j N:ℝ)) d) (hl : 0 < d+c) (r : ℝ) :
    ∀ᶠ N in atTop, (1-f N)^(j N) ≤ E (-r) N := by
  have hm := ((Upper.const (abs_nonneg r)).mul Upper.size).lt (hj.mul hf) (by linarith)
  filter_upwards [hm,hu] with N h₁ h₂
  have hv : 1-f N ≤ Real.exp (-(f N)) := by linarith [add_one_le_exp (-(f N))]
  refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h₂) hv (j N)) ?_
  rw [← exp_nat_mul,E,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (le_abs_self r) (Nat.cast_nonneg (α := ℝ) N)]

theorem Lower.ceiling (hf : Lower f c) : Lower (fun N => (⌈f N⌉₊:ℝ)) c :=
  hf.of_le (Eventually.of_forall fun _ => Nat.le_ceil _)

theorem Upper.floor (hf : Upper f c) : Upper (fun N => (⌊f N⌋₊:ℝ)) c :=
  hf.of_le (hf.nn.mono fun _ h => ⟨Nat.cast_nonneg _,Nat.floor_le h⟩)

theorem Lower.root (hf : Lower f c) : Lower (fun N => √(f N)) (c/2) := by
  intro r hr
  filter_upwards [hf (show r+r < c by linarith)] with N h
  rw [plus] at h
  exact le_sqrt_of_sq_le (by rw [sq];exact h)

theorem Upper.root (hf : Upper f c) : Upper (fun N => √(f N)) (c/2) := by
  refine ⟨Eventually.of_forall fun _ => sqrt_nonneg _,fun {r} h => ?_⟩
  filter_upwards [hf.bound (show c < r+r by linarith)] with N hv
  rw [plus] at hv
  exact sqrt_le_iff.mpr ⟨(pos ..).le,by rw [sq];exact hv⟩

theorem Lower.nat (hf : Lower f c) (hc : 0 < c) {j : ℕ → ℕ} (he : ∀ N, f N = j N) :
    Tendsto j atTop atTop := by
  have hl := hf.unbounded hc
  simp only [funext he] at hl
  exact tendsto_natCast_atTop_iff.mp hl

theorem converge (hc : c < d) :
    Tendsto (fun N => E c N/E d N) atTop (𝓝 0) := by
  simp only [div_eq_mul_inv,← minus,← plus]
  exact vanish (by linarith)

end Scale
end Competing
