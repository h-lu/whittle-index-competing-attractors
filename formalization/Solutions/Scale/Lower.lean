module
public import Solutions.Scale.Upper

/-! Lower estimates and strict separation at exponential speed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Filter Topology Real
namespace Scale
variable {c d e r s : ℝ} {f g : ℕ → ℝ} {N : ℕ}

def Lower (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ⦃r⦄, r < c → ∀ᶠ N in atTop, E r N ≤ f N

theorem Upper.lt (hf : Upper f c) (hg : Lower g d) (h : c < d) :
    ∀ᶠ N in atTop, f N < g N := by
  obtain ⟨s,hs,hs'⟩ := exists_between h
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  filter_upwards [hf.bound hr,hg hs',eventually_gt_atTop 0] with N h₁ h₂ h₃
  exact h₁.trans_lt (lt_of_lt_of_le (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right hr' (Nat.cast_pos.mpr h₃))) h₂)

namespace Lower
theorem exp (c) : Lower (E c) c := fun _ h => Eventually.of_forall (mono h.le)

theorem pos' (hf : Lower f c) : ∀ᶠ N in atTop, 0 < f N :=
  (hf (show c-1 < c by linarith)).mono fun _ h => (pos ..).trans_le h

theorem small (hf : Lower f c) (h : d ≤ c) : Lower f d :=
  fun _ hr => hf (hr.trans_le h)

theorem of_le (hf : Lower f c) (h : ∀ᶠ N in atTop, f N ≤ g N) : Lower g c :=
  fun _ hr => ((hf hr).and h).mono fun _ hh => hh.1.trans hh.2

theorem const (hc : 0 < c) : Lower (fun _ => c) 0 :=
  fun _ h => (vanish h).eventually (ge_mem_nhds hc)

theorem mul (hf : Lower f c) (hg : Lower g d) : Lower (fun N => f N*g N) (c+d) := by
  intro r hr
  let a := ((c+d)-r)/2
  filter_upwards [hf (show c-a < c by unfold a;linarith),
    hg (show d-a < d by unfold a;linarith),hf.pos'] with N h₁ h₂ h₃
  rw [show r = (c-a)+(d-a) by unfold a;ring,plus]
  exact mul_le_mul h₁ h₂ (pos ..).le h₃.le

theorem pow (hf : Lower f c) (n : ℕ) : Lower (fun N => f N ^ n) (n*c) := by
  induction n with
  | zero => simpa using const (zero_lt_one : (0:ℝ) < 1)
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem inv (hf : Lower f c) : Upper (fun N => (f N)⁻¹) (-c) := by
  refine ⟨hf.pos'.mono fun _ h => (inv_pos.mpr h).le,fun {s} hs => ?_⟩
  filter_upwards [hf (show -s < c by linarith)] with N h
  rw [← neg_neg s,minus]
  exact inv_anti₀ (pos ..) h

theorem unbounded (hf : Lower f c) (hc : 0 < c) : Tendsto f atTop atTop := by
  obtain ⟨r,hr,hr'⟩ := exists_between hc
  exact tendsto_atTop_mono' _ (hf hr') (diverge hr)

end Lower

theorem Upper.inverse (hf : Upper f c) (h : ∀ᶠ N in atTop, 0 < f N) :
    Lower (fun N => (f N)⁻¹) (-c) := by
  intro r hr
  filter_upwards [hf.bound (show c < -r by linarith),h] with N h₁ h₂
  simpa [minus] using inv_anti₀ h₂ h₁

theorem Lower.floor (hf : Lower f c) (hc : 0 < c) :
    Lower (fun N => (⌊f N⌋₊:ℝ)) c := by
  refine (((Lower.const (show (0:ℝ) < 1/2 by norm_num)).mul hf).small (by linarith : c ≤ 0+c)).of_le ?_
  filter_upwards [(hf.unbounded hc).eventually (eventually_ge_atTop 2)] with N h
  linarith [Nat.lt_floor_add_one (f N)]

theorem Upper.ceil (hf : Upper f c) (hc : 0 ≤ c) :
    Upper (fun N => (⌈f N⌉₊:ℝ)) c := by
  refine (hf.add ((Upper.const zero_le_one).lift hc)).of_le ?_
  exact hf.nn.mono fun _ h => ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one h).le⟩

end Scale
end Competing
