module
public import Solutions.Capacity.Reference

/-! Sharp exponential leakage from the reference ball. Apply the
finite-table estimate and Pinsker to the auxiliary kernel with all rows
equal to π. Its count projection is exactly the empirical law of iid draws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
variable {d : ℕ} {p : V d} {b : Budget} {e : ℝ}

theorem budgets.log (S : Set ℝ) (he : 0 < e) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ b in budgets S, K * Real.log (b.N+1:ℝ) / b.N ≤ e := by
  filter_upwards [(grow S).eventually (nat_large (pow_pos he 2) ((4*K)^2))] with b hb
  exact log_test b.one_le hk he.le hb

theorem budgets.card (S : Set ℝ) (he : 0 < e) (d : ℕ) :
    ∀ᶠ b in budgets S, (Fintype.card (Cell d b):ℝ) ≤ b.decay (-e) := by
  filter_upwards [log S he (Nat.cast_nonneg d)] with b hb
  rw [Budget.decay_neg]
  apply le_trans _ (exp_le_exp.mpr ((div_le_iff₀ b.N_real).mp hb))
  rw [exp_nat_mul,exp_log (by positivity)]
  exact_mod_cast Cell.card_le d b

theorem Arm.sharp {D : Arm d} (hD : D.Stochastic) (hp : D.positive) (S : Set ℝ) (he : 0 < e) :
    ∀ᶠ b in budgets S, ∀ x : Cell d b, ∀ r : ℝ, 0 ≤ r →
      (wChain hD b).inside 1 x (Cell.isIn (ball (D.fluid b.alpha (Cell.pt x)) r))
        (b.decay (2*r^2-e)) := by
  filter_upwards [budgets.log S (half_pos he) (stepConstant_pos hp).le,
    budgets.card S (half_pos he) d] with b hb hc
  intro x r hr
  rw [FinChain.inside,pow_one,FinChain.apply]
  have ht (i : Cell d b) :
      (wChain hD b).P x i * FinChain.miss
        (Cell.isIn (ball (D.fluid b.alpha (Cell.pt x)) r)) i ≤ b.decay (2*r^2-e/2) := by
    rw [FinChain.miss]
    split
    · rw [mul_zero];exact (b.decay_pos _).le
    next hi =>
      rw [mul_one]
      have hv : r ≤ tv (Cell.pt i) (D.fluid b.alpha (Cell.pt x)) :=
        le_of_not_gt fun h => hi ⟨i.simplex,h.le⟩
      have hh := oneCost_pinsker hD hp b.alpha x.simplex i.simplex
      have hu := (abs_le.mp ((count_estimate hD hp x.valid i.valid).2.trans hb)).1
      refine (decay_log (wChain_pos hD hp x i) b).symm.trans_le (b.decay_anti.antitone ?_)
      change _ ≤ -Real.log (D.countStep x.val (wCounts b x.val) i.val) / b.N
      unfold Cell.pt at *
      linarith [pow_le_pow_left₀ hr hv 2]
  refine (sum_le_sum (s := univ) (fun i _ => ht i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (b.decay_pos _).le).trans_eq ?_
  rw [← b.decay_add];congr 1;ring

namespace Capacity

def fresh (hp : simplex p) : FinChain (State d) where
  P _ j := p j
  nonneg _ := hp.1
  total _ := hp.2

theorem fresh_fluid (hp : simplex p) {x : V d} (hx : simplex x) (q : ℝ) :
    (fresh hp).clone.fluid q x = p := by
  rw [Arm.fluid_weighted]
  have hv (i u) : (fresh hp).clone.row i u = p := rfl
  simp only [hv,← sum_smul,Support.priority_total hx,one_smul]

theorem outside (hd : 0 < d) (hp : simplex p) (hv : ∀ i, 0 < p i)
    (S : Set ℝ) (he : 0 < e) :
    ∀ᶠ b in budgets S, ∀ r : ℝ, 0 ≤ r →
      ∑ x : Pop d b, iid p x * FinChain.miss (Cell.isIn (ball p r)) (cellOf x) ≤
        b.decay (2*r^2-e) := by
  have hs := (fresh hp).stochastic hd
  filter_upwards [Arm.sharp hs (fun _ _ => hv) S he] with b hb
  intro r hr
  let i : Cell d b := cellOf (fun _ => ⟨0,hd⟩)
  have h1 : ∀ j k, ((fresh hp).mat^1) j k = p k := by rw [pow_one];intros;rfl
  rw [← (fresh hp).reset hd one_pos h1 _ i]
  have h2 := hb i r hr
  rw [fresh_fluid hp i.simplex] at h2
  exact h2

end Capacity
end Competing
