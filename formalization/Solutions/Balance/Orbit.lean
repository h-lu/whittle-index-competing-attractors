module
public import Solutions.Fixed.Prepared
public import Solutions.Excursion.Cycle

/-! One complete period starting at either the fixed point or any phase of the expensive orbit. The baseline is explicitly the relaxation value. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory
namespace Balance
open Candidate Support
variable {d : ℕ} {b : Budget} {C : Construction d} {D : Arm d} {q : ℝ}
  {x : V d} {L e : ℝ} {n l : ℕ} {m : Bool}

def rate (C : Construction d) (m : Bool) := if m then C.cycleCost else 0

def center (C : Construction d) (q : ℝ) (x : V d) (m : Bool) :=
  if m then x ∈ C.H q else x = C.π

variable (hc : Calendar.Prepared C) (hq : b.alpha ∈ C.J.closed)
  (hx : center C b.alpha x m)

theorem rate_range (C : Construction d) (m : Bool) :
    rate C m ∈ Set.Icc 0 C.K := by
  cases m
  · exact ⟨le_refl _,C.K_pos.le⟩
  exact ⟨by change 0 ≤ C.cycleCost;unfold Construction.cycleCost; positivity,C.cycle_le⟩

include hc hq hx in
theorem period_cost :
    ∑ j ∈ range C.L, C.D.residualAt b.alpha 0 ((C.D.fluid b.alpha)^[j] x) =
      C.L * rate C m := by
  have hr := hc.regions
  have hd := hc.data.1.1
  cases m
  · change x = C.π at hx
    subst x
    rw [rate,ite_eq_right Bool.false_ne_true,mul_zero]
    apply sum_eq_zero
    intro j _
    have hm := hr.stay hq (show C.π ∈ C.A₀ from
      ⟨hr.2.2.1,by rw [tv_self];exact hr.radius.le⟩) j
    have hu := ((hr.2.2.2.1 _ hq).2.2.2.2.2.1 _ hm).2.2.2
    exact sum_eq_zero fun i _ => sum_eq_zero fun a _ => by
      rcases (priority_pos hm.1 b.alpha i a).eq_or_lt with he|he
      · rw [← he,zero_mul]
      rw [hu i a he,mul_zero]
  change x ∈ C.H b.alpha at hx
  have ho := hr.site hq
  have hc₁ : (C.H b.alpha).card = C.L := (hr.2.2.2.1 _ hq).1.card
  have h0 := ho.sum_residual hd (ν := 0) ⟨b.alpha_pos.le,b.alpha_lt.le⟩
    (by rw [(hc.dynamics.1 _ hq).2.1,hc.prices.2.2.2.1,zero_mul,add_zero])
  have hs := ho.sum_iters hd hx (C.D.residualAt b.alpha 0) 1
  rw [hc₁,mul_one,Nat.cast_one,one_mul,h0,hc₁,(hc.prices.2.2.2.2.2.2.2 _ hq).2.2.2] at hs
  exact hs

theorem residual_bound (D : Arm d) (q : ℝ) (x y : V d) :
    |D.residualAt q 0 x - D.residualAt q 0 y| ≤ costBound (D.slack 0)*‖x-y‖ := by
  simpa only [Arm.residualAt,smul_eq_mul,sub_self,abs_zero,zero_add,Real.norm_eq_abs]
    using weighted_diff (D.slack 0) q q x y

theorem track (h : D.Lip L) (he : 0 ≤ e)
    (Y : ℕ → V d) (h0 : ‖Y 0-x‖ ≤ e)
    (hy : ∀ j, j < l → ‖Y (j+1) - D.fluid q (Y j)‖ ≤ e) (hn : n ≤ l) :
    ‖Y n - (D.fluid q)^[n] x‖ ≤ (1+L)^l * e := by
  have h1 : 1 ≤ 1 + L := le_add_of_nonneg_right h.1.le
  suffices hh : ‖Y n - (D.fluid q)^[n] x‖ ≤ (1+L)^n * e from
    hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hn) he)
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [iterate_succ_apply']
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D.fluid q (Y n)) _).trans ?_
    have hv := h.fluid q q (Y n) ((D.fluid q)^[n] x)
    rw [sub_self,abs_zero,zero_add] at hv
    refine (add_le_add (hy n hn) (hv.trans (mul_le_mul_of_nonneg_left (ih (by omega)) h.1.le))).trans ?_
    have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n) h1) he
    rw [pow_succ];linarith

end Balance
end Competing
