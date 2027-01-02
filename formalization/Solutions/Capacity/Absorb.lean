module
public import Solutions.Capacity.Comparison

/-! The exponential margin absorbs the polynomial prefactor and the
rare-event term, uniformly over every legal selector and its stationary law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
open Candidate FinChain
variable {d : ℕ} {C : Construction d} {b : Budget} {e c l : ℝ}

theorem budgets.poly (S : Set ℝ) (he : 0 < e) (K : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (n : ℕ) : ∀ᶠ b in budgets S, K * b.decay e * b.N ^ n ≤ c := by
  filter_upwards [log S (half_pos he) (Nat.cast_nonneg n),
    (decay S (half_pos he)).eventually (gt_mem_nhds (div_pos hc (show 0 < K+1 by linarith)))]
    with b hb hk
  have hv : (b.N:ℝ)^n ≤ b.decay (-(e/2)) := by
    rw [Budget.decay_neg]
    apply le_trans _ (exp_le_exp.mpr ((div_le_iff₀ b.N_real).mp hb))
    rw [exp_nat_mul,exp_log (by positivity)]
    exact pow_le_pow_left₀ b.N_real.le (by linarith) _
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg hK (b.decay_pos _).le)).trans ?_
  rw [mul_assoc,← b.decay_add,show e+-(e/2)=e/2 by ring,mul_comm]
  exact (mul_le_mul_of_nonneg_left (by linarith : K ≤ K+1) (b.decay_pos _).le).trans
    ((lt_div_iff₀ (by linarith : 0 < K+1)).mp hk).le

theorem Budget.growth (b : Budget) (he : 0 ≤ e) : 1 ≤ b.decay (-e) :=
  b.decay_zero.symm.trans_le (b.decay_anti.antitone (neg_nonpos.mpr he))

namespace Capacity

def mainTerm (C : Construction d) (b : Budget) := C.cheapest * C.shortage b
def tailProb (C : Construction d) (b : Budget) (e : ℝ) :=
  b.decay (C.capRate b.alpha) * b.decay (4*e)

structure Ready (C : Construction d) (b : Budget) (n : ℕ) (e l : ℝ) : Prop where
  pos : 0 < e
  tiny : b.decay e ≤ 1/8
  cost : 0 < mainTerm C b
  small : ∀ L : ℝ, 0 ≤ L →
    multiplier C (b.decay (-e)) * excess b n (b.decay (4*e)) l (tailProb C b e) L ≤
      b.decay e * (mainTerm C b + L)

theorem ready (hp : prices C) (hj : C.J.nontrivial) (he : 0 < e) (hl : 0 < l) (n : ℕ) :
    ∀ᶠ b in budgets C.J.closed, Ready C b n e l := by
  obtain ⟨c,u,hc,_,hh⟩ := hp.order hj
  have hs := hp.2.2.2.2.2.1
  let M := 3*(C.cheapest+C.K)
  have hM : 0 < M := by unfold M;linarith [C.K_pos]
  have h2 : 0 < 2*e := by positivity
  filter_upwards [budgets.quota _,budgets.poly _ h2 M hM.le (mul_pos hs hc) 2,
    budgets.poly _ h2 (M*(n+1:ℝ)/l) (by positivity) zero_lt_one 1,
    (budgets.decay _ he).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with b hq hb hu ht
  have h0 : C.cheapest*c*C.capScale b ≤ mainTerm C b := by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hh _ hq).1 hs.le
  refine ⟨he,ht.le,lt_of_lt_of_le (mul_pos (mul_pos hs hc) (C.capScale_pos _)) h0,?_⟩
  intro L hL
  have hm : M * b.decay (2*e) * b.decay (C.capRate b.alpha) ≤ mainTerm C b := by
    have h := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Comparison.sqrt_le_N b) b.N_real.le) (mul_nonneg hM.le (b.decay_pos (2*e)).le))
    rw [sq] at hb
    refine le_trans ?_ h0
    unfold Construction.capScale
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos b.N_real b.sqrt_pos)]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (h.trans hb) (b.decay_pos (C.capRate b.alpha)).le)
    unfold Budget.decay
    ring
  rw [pow_one] at hu
  have h' := add_le_add hm (mul_le_mul_of_nonneg_right hu hL)
  rw [one_mul] at h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (b.decay_pos e).le)
  unfold multiplier excess tailProb M
  rw [show b.decay (4*e) = b.decay (2*e) * b.decay e * b.decay e by
    rw [← b.decay_add,← b.decay_add];congr 1;ring]
  have hd := b.cancel_decay e
  linear_combination (3*(C.cheapest+C.K)*b.decay (2*e) * b.decay e *
    (b.decay (C.capRate b.alpha) + (n+1:ℝ)*(b.N/l*L))) * hd

namespace Ready
variable {Q : FinChain (State d)} {n : ℕ} {G : Cell d b → Prop}
  {a : CountRule d b} {p : Cell d b → ℝ}
  (h : Ready C b n e l)
  (w : Window C Q G n (b.decay (4*e)) l (tailProb C b e)) (ha : Legal a)
  (hs : (Arm.kernel w.good.1 a ha).Balanced p)
include h w ha hs

theorem low :
    (1-4*b.decay e)*mainTerm C b ≤ av p (C.charge a) := by
  let L := av p (C.charge a)
  have hv : mainTerm C b ≤ L + b.decay e * (mainTerm C b + L) :=
    (w.lower ha hs (b.growth h.pos.le)).trans (add_le_add le_rfl (h.small _ (w.scale ha hs).1))
  by_cases hh : L ≤ mainTerm C b
  · have hu := mul_le_mul_of_nonneg_left hh (b.decay_pos e).le
    change _ ≤ L
    linarith [mul_pos (b.decay_pos e) h.cost]
  exact le_trans (by linarith [mul_pos (b.decay_pos e) h.cost] :
    (1-4*b.decay e)*mainTerm C b ≤ mainTerm C b) (le_of_not_ge hh)

theorem high (hr : Repair C G (b.decay (4*e)) (b.decay (-e)) a w.good.1 ha) :
    av p (C.charge a) ≤ (1+4*b.decay e)*mainTerm C b := by
  let L := av p (C.charge a)
  have hv : L ≤ mainTerm C b + b.decay e * (mainTerm C b + L) :=
    (w.upper ha hs (b.growth h.pos.le) hr).trans (add_le_add le_rfl (h.small _ (w.scale ha hs).1))
  have ht : 0 ≤ L := (w.scale ha hs).1
  have hh : L ≤ 2*mainTerm C b := by
    linarith [mul_le_mul_of_nonneg_right h.tiny (add_nonneg h.cost.le ht),h.cost]
  change L ≤ _
  linarith [mul_le_mul_of_nonneg_left hh (b.decay_pos e).le,mul_pos (b.decay_pos e) h.cost]

theorem leak (hr : Repair C G (b.decay (4*e)) (b.decay (-e)) a w.good.1 ha) :
    av p (miss G) ≤ b.decay e * (3*mainTerm C b) := by
  obtain ⟨v,hv,he⟩ := w.outer
  obtain ⟨h0,h1⟩ := w.overhead ha hs
  have ht := hs.last_high (w.rows.same w.good ha) (miss_unit G).1 (miss_unit G).2
    w.prob w.out hr.out he
  have hv' := (hs.lost_time hr.hit hr.time).trans
    (mul_le_mul_of_nonneg_left ((ht.trans (add_le_add hv.2 le_rfl)).trans h1) (b.decay_pos _).le)
  have hm : b.decay (-e) ≤ multiplier C (b.decay (-e)) :=
    le_mul_of_one_le_left (b.decay_pos _).le (by linarith [C.K_one,w.price.2.2.2.2.2.1])
  have hu := hv'.trans ((mul_le_mul_of_nonneg_right hm
    ((add_nonneg (hv.1.trans hv.2) h0).trans h1)).trans (h.small _ (w.scale ha hs).1))
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (b.decay_pos _).le)
  linarith [h.high w ha hs hr,mul_le_mul_of_nonneg_right h.tiny h.cost.le,h.cost]

end Ready
end Capacity
end Competing
