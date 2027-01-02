module
public import Solutions.Neutral.Packing

/-! A quadratic upper bound with a strict margin for the capacity
divergence, obtained by controlling its curvature on [q,a]. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace Competing.Capacity
variable {q a x ε : ℝ}

def diff (a ε x : ℝ) :=
  x * log (x/a) + (1-x) * log ((1-x)/(1-a)) - 2*(1+ε)*(a-x)^2

def grad (a ε x : ℝ) :=
  log (x/a) - log ((1-x)/(1-a)) + 4*(1+ε)*(a-x)

theorem first_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) :
    HasDerivAt (diff a ε) (grad a ε x) x := by
  have ha' := ha.1
  have hu := sub_pos.mpr ha.2
  have h := hx.1
  have hv := sub_pos.mpr hx.2
  have hi := hasDerivAt_id' x
  have h1 := hi.mul ((hi.div_const a).log (div_pos h ha').ne')
  have h2 := (hi.const_sub 1).mul (((hi.const_sub 1).div_const (1-a)).log (div_pos hv hu).ne')
  have h3 := ((hi.const_sub a).pow 2).const_mul (2*(1+ε))
  convert (h1.add h2).sub h3 using 1
  · rfl
  unfold grad
  norm_num
  field_simp
  ring

theorem next_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) :
    HasDerivAt (grad a ε) (1/(x*(1-x)) - 4*(1+ε)) x := by
  have ha' := ha.1
  have hu := sub_pos.mpr ha.2
  have h := hx.1
  have hv := sub_pos.mpr hx.2
  have hi := hasDerivAt_id' x
  have h1 := (hi.div_const a).log (div_pos h ha').ne'
  have h2 := ((hi.const_sub 1).div_const (1-a)).log (div_pos hv hu).ne'
  convert (h1.sub h2).add ((hi.const_sub a).const_mul (4*(1+ε))) using 1
  · rfl
  field_simp
  ring

theorem curvature (he : 0 < ε) (hu : 64*ε ≤ 1) (hl : 1/2 ≤ x) (hx : x ≤ 1/2+ε) :
    1/(x*(1-x)) - 4*(1+ε) ≤ 0 := by
  rw [sub_nonpos,div_le_iff₀ (mul_pos (by linarith : 0 < x) (by linarith : 0 < 1-x))]
  have hv := pow_le_pow_left₀ (show 0 ≤ x-1/2 by linarith) (show x-1/2 ≤ ε by linarith) 2
  have hw := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*(1+ε))
  have ht := mul_le_mul_of_nonneg_right (by linarith : 4*(1+ε) ≤ 8) (sq_nonneg ε)
  linarith [mul_le_mul_of_nonneg_right hu he.le]

theorem quadratic (he : 0 < ε) (hu : 64*ε ≤ 1) (hl : 1/2 ≤ q) (hq : q ≤ a) (ha : a ≤ 1/2+ε) :
    q * log (q/a) + (1-q) * log ((1-q)/(1-a)) ≤ 2*(1+ε)*(a-q)^2 := by
  have h1 : a ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h2 : Set.Icc q a ⊆ Set.Ioo (0:ℝ) 1 :=
    fun x hx => ⟨lt_of_lt_of_le (by linarith) hx.1,hx.2.trans_lt h1.2⟩
  have h3 : AntitoneOn (grad a ε) (Set.Icc q a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc q a)
      (fun _ hx => (next_deriv h1 (h2 hx) ε).continuousAt.continuousWithinAt)
      (fun _ hx => (next_deriv h1 (h2 (interior_subset hx)) ε).hasDerivWithinAt)
      (fun _ hx => curvature he hu (hl.trans (interior_subset hx).1) ((interior_subset hx).2.trans ha))
  have h4 : grad a ε a = 0 := by
    simp [grad,div_self h1.1.ne',div_self (sub_pos.mpr h1.2).ne']
  have h5 : MonotoneOn (diff a ε) (Set.Icc q a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q a)
      (fun _ hx => (first_deriv h1 (h2 hx) ε).continuousAt.continuousWithinAt)
      (fun _ hx => (first_deriv h1 (h2 (interior_subset hx)) ε).hasDerivWithinAt)
      (fun _ hx => h4.symm.trans_le (h3 (interior_subset hx) ⟨hq,le_rfl⟩ (interior_subset hx).2))
  have h6 : diff a ε a = 0 := by
    simp [diff,div_self h1.1.ne',div_self (sub_pos.mpr h1.2).ne']
  exact sub_nonpos.mp ((h5 ⟨le_rfl,hq⟩ ⟨hq,le_rfl⟩ hq).trans_eq h6)

end Competing.Capacity
