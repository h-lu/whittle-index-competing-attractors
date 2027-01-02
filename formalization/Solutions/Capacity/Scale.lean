module
public import Solutions.Capacity.Selectors

/-! Comparison scales. The shortfall uses the implemented rational
quota. The Bernoulli divergence stays strictly positive throughout J. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
open Capacity
variable {d : ℕ} {C : Construction d} {b : Budget} {c e : ℝ}

theorem Budget.exp_eq (b : Budget) (x : ℝ) : exp (-x*b.N) = b.decay x := by
  rw [Budget.decay,neg_mul,mul_comm,neg_mul]

theorem Construction.capScale_le (C : Construction d) (b : Budget) :
    C.capScale b ≤ b.decay (C.capRate b.alpha) :=
  div_le_self (b.decay_pos _).le (one_le_mul_of_one_le_of_one_le b.one_le (one_le_sqrt.mpr b.one_le))

theorem Budget.capScale_lower (b : Budget) (C : Construction d)
    (hh : b.decay e * (b.N:ℝ)^2 ≤ c) :
    b.decay (C.capRate b.alpha + e) ≤ c*C.capScale b := by
  rw [Budget.decay_add,Construction.capScale,← mul_div_assoc,le_div_iff₀ (mul_pos b.N_real b.sqrt_pos),
    mul_assoc,mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (b.decay_pos _).le
  rw [sq] at hh
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Comparison.sqrt_le_N b) b.N_real.le) (b.decay_pos _).le).trans hh

namespace Candidate.prices
variable (hp : prices C) (hj : C.J.nontrivial)
include hp hj

theorem capacity_pos {q} (hq : q ∈ C.J.closed) : 0 < C.capRate q := by
  have h := hp.a_mem hj
  have h1 : 0 < q := (Rat.cast_pos.mpr hj.1).trans_le hq.1
  have h2 := (hp.2.2.2.2.2.2.2 _ hq).1
  have h3 := sub_pos.mpr (h2.trans h.2)
  have h4 := sub_pos.mpr h.2
  have hv := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos h.1 h1)
    (one_lt_div h1 |>.mpr h2).ne') h1
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h4 h3)) h3.le
  rw [log_div h.1.ne' h1.ne',mul_sub q _ 1,mul_div_cancel₀ _ h1.ne'] at hv
  rw [log_div h4.ne' h3.ne',mul_sub (1-q) _ 1,mul_div_cancel₀ _ h3.ne'] at hu
  rw [Construction.capRate,log_div h1.ne' h.1.ne',log_div h3.ne' h4.ne']
  linarith

theorem cap_continuous : ContinuousOn C.capRate C.J.closed := by
  intro q hq
  have h := hp.a_mem hj
  have h1 : 0 < q := (Rat.cast_pos.mpr hj.1).trans_le hq.1
  have h2 := (hp.2.2.2.2.2.2.2 _ hq).1
  have h3 := sub_pos.mpr (h2.trans h.2)
  have h4 := sub_pos.mpr h.2
  have ha := h.1
  apply ContinuousAt.continuousWithinAt
  unfold Construction.capRate
  fun_prop (disch := first | positivity | assumption)

theorem capacity_band :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ q ∈ C.J.closed, l ≤ C.capRate q ∧ C.capRate q ≤ u := by
  have hn : C.J.closed.Nonempty := ⟨C.J.left,le_rfl,by exact_mod_cast hj.2.1.le⟩
  obtain ⟨x,hx,hl⟩ := isCompact_Icc.exists_isMinOn hn (hp.cap_continuous hj)
  obtain ⟨y,hy,hu⟩ := isCompact_Icc.exists_isMaxOn hn (hp.cap_continuous hj)
  exact ⟨_,_,hp.capacity_pos hj hx,hp.capacity_pos hj hy,fun _ hq => ⟨hl hq,hu hq⟩⟩

theorem main_order :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ b : Budget, b.alpha ∈ C.J.closed →
      l*C.capScale b ≤ mainTerm C b ∧ mainTerm C b ≤ u*C.capScale b := by
  obtain ⟨l,u,hl,hu,hh⟩ := hp.order hj
  have h := hp.2.2.2.2.2.1
  refine ⟨_,_,mul_pos h hl,mul_pos h hu,fun b hb => ?_⟩
  simp only [mul_assoc,mainTerm]
  exact ⟨mul_le_mul_of_nonneg_left (hh b hb).1 h.le,mul_le_mul_of_nonneg_left (hh b hb).2 h.le⟩

theorem main_exp :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ b in budgets C.J.closed,
      b.decay M ≤ mainTerm C b / 2 ∧ 2*mainTerm C b ≤ b.decay c := by
  obtain ⟨l,u,hl,hu,hh⟩ := hp.main_order hj
  obtain ⟨x,y,hx,hy,hb⟩ := hp.capacity_band hj
  refine ⟨x/2,y+1,half_pos hx,by positivity,?_⟩
  filter_upwards [budgets.quota _,budgets.absorb _ hx (2*u),
    budgets.poly _ zero_lt_one 1 zero_le_one (half_pos hl) 2] with b hq hc hd
  rw [one_mul] at hd
  constructor
  · refine ((b.decay_anti.antitone (add_le_add (hb _ hq).2 le_rfl)).trans
      (b.capScale_lower C hd)).trans ?_
    linarith [(hh b hq).1]
  refine le_trans ?_ hc
  have hv := (hh b hq).2.trans (mul_le_mul_of_nonneg_left
    ((C.capScale_le b).trans (b.decay_anti.antitone (hb _ hq).1)) hu.le)
  linarith

theorem main_leak (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed,
      b.decay e * (3*mainTerm C b) ≤ b.decay (C.capRate b.alpha + e/2) := by
  obtain ⟨l,u,hl,hu,hh⟩ := hp.main_order hj
  filter_upwards [budgets.quota _,budgets.absorb _ he (3*u)] with b hq hc
  rw [Budget.decay_add]
  have h := (hh b hq).2.trans (mul_le_mul_of_nonneg_left (C.capScale_le b) hu.le)
  linarith [mul_le_mul_of_nonneg_left h (b.decay_pos e).le,
    mul_le_mul_of_nonneg_left hc (b.decay_pos (C.capRate b.alpha)).le]

end Candidate.prices
end Competing
