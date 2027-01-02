module
public import Solutions.Island.Stall

/-! One-sided exponential estimates, including subexponential coefficients. The exponent is per physical label. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

def E (c : ℝ) (N : ℕ) := exp (c*N)
theorem pos (c N) : 0 < E c N := exp_pos _
theorem mono (h : c ≤ d) (N : ℕ) : E c N ≤ E d N :=
  exp_monotone (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
theorem plus (c d N) : E (c+d) N = E c N * E d N := by rw [E,add_mul,exp_add];rfl
theorem minus (c N) : E (-c) N = (E c N)⁻¹ := by rw [E,neg_mul,exp_neg];rfl
theorem diverge (hc : 0 < c) : Tendsto (E c) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
theorem vanish (hc : c < 0) : Tendsto (E c) atTop (𝓝 0) := by
  have ht := (diverge (neg_pos.mpr hc)).inv_tendsto_atTop
  simpa only [Pi.inv_def,← minus,neg_neg,Function.comp_def] using ht

structure Upper (f : ℕ → ℝ) (c : ℝ) : Prop where
  nn : ∀ᶠ N in atTop, 0 ≤ f N
  bound : ∀ {r}, c < r → ∀ᶠ N in atTop, f N ≤ E r N

namespace Upper

theorem exp (c) : Upper (E c) c :=
  ⟨Eventually.of_forall fun _ => (pos ..).le,fun {_} h => Eventually.of_forall (mono h.le)⟩

theorem const (hc : 0 ≤ c) : Upper (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc,fun {_} h => (diverge h).eventually (eventually_ge_atTop _)⟩

theorem size : Upper (fun N => (N:ℝ)) 0 := by
  refine ⟨Eventually.of_forall Nat.cast_nonneg,fun {r} hr => ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4/r^2))]
    with N hN
  have hh := (div_le_iff₀ (by positivity)).mp hN
  have hv : r/2*N ≤ Real.exp (r/2*N) := by linarith [add_one_le_exp (r/2*N)]
  rw [show r = r/2+r/2 by ring,plus]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)])
    (mul_self_le_mul_self (by positivity) hv)

theorem lift (hf : Upper f c) (h : c ≤ d) : Upper f d :=
  ⟨hf.nn,fun {_} hr => hf.bound (h.trans_lt hr)⟩

theorem of_le (hf : Upper f c) (h : ∀ᶠ N in atTop, 0 ≤ g N ∧ g N ≤ f N) :
    Upper g c :=
  ⟨h.mono fun _ hh => hh.1,fun {_} hr =>
    (h.and (hf.bound hr)).mono fun _ hh => hh.1.2.trans hh.2⟩

theorem mul (hf : Upper f c) (hg : Upper g d) : Upper (fun N => f N*g N) (c+d) := by
  refine ⟨(hf.nn.and hg.nn).mono fun _ h => mul_nonneg h.1 h.2,fun {r} hr => ?_⟩
  let a := (r-(c+d))/2
  filter_upwards [hf.bound (show c < c+a by unfold a;linarith),
    hg.bound (show d < d+a by unfold a;linarith),hg.nn] with N h₁ h₂ h₃
  rw [show r = (c+a)+(d+a) by unfold a;ring,plus]
  exact mul_le_mul h₁ h₂ h₃ (pos ..).le

theorem add (hf : Upper f c) (hg : Upper g c) : Upper (fun N => f N+g N) c := by
  refine ⟨(hf.nn.and hg.nn).mono fun _ h => add_nonneg h.1 h.2,fun {r} hr => ?_⟩
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  filter_upwards [hf.bound hd,hg.bound hd,
    ((const (by norm_num : (0:ℝ) ≤ 2)).mul (exp d)).bound (show 0+d < r by linarith)]
    with N h₁ h₂ h₃
  linarith

theorem pow (hf : Upper f c) (n : ℕ) : Upper (fun N => f N ^ n) (n*c) := by
  induction n with
  | zero => simpa using const (zero_le_one : (0:ℝ) ≤ 1)
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem null (hf : Upper f c) (hc : c < 0) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨r,h,h'⟩ := exists_between hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanish h') hf.nn (hf.bound h)

end Upper

end Scale
end Competing
