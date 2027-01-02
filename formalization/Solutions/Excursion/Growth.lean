module
public import Solutions.Excursion.Drift
public import Solutions.Recovery.Uniform

/-! Exponential growth of the actual worst mean on all of J follows
from finite landing, separation and the positive count kernel. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {b : Budget} {C : Construction d}

theorem Arm.w_uniform (hD : D.Stochastic) (hp : D.positive) (S : Set ℝ) :
    ∀ᶠ b in budgets S, ∀ i j, b.decay (D.amp+1) ≤ (wChain hD b).P i j := by
  obtain ⟨δ,N,hδ,_⟩ := Alg.PassPack.sizes D (show (0:ℚ) < 1 from one_pos) 1
  filter_upwards [(budgets.grow S).eventually (eventually_ge_atTop N)] with b hb
  have h := hδ.sound hp (by simp) hb
  intro i j
  have he := h.kernel hD hp (q := b.alpha) (by rw [sub_self,abs_zero]; exact h.pos)
    i.simplex j.simplex (m := i) (l := j) (by rw [tv_self]; positivity)
    (by rw [tv_self]; positivity)
  have ha := oneCost_cap hD hp b.alpha i.simplex j.simplex
  refine (b.decay_anti.antitone ?_).trans_eq (decay_log (wChain_pos hD hp i j) b)
  rw [negLog]
  rw [Rat.cast_one] at he
  linarith [abs_le.mp he]

theorem Budget.upper_time {p T a : ℝ} (ht : 0 ≤ T) (hp : b.decay a ≤ p)
    (he : T * p ≤ 2) :
    T ≤ exp ((a+1)*b.N) := by
  apply le_of_mul_le_mul_right _ (b.decay_pos a)
  rw [← b.decay_neg,← b.decay_add,show -(a+1)+a = -1 by ring,b.decay_neg]
  exact (mul_le_mul_of_nonneg_left hp ht).trans
    (he.trans (by linarith [b.one_le,add_one_le_exp (1*(b.N:ℝ))]))

theorem Budget.lower_time {T c : ℝ} (ht : 0 ≤ T) (hc : 3*b.decay c ≤ b.decay (c/2))
    (he : 1 ≤ 3*T*b.decay c) : exp (c/2*b.N) ≤ T := by
  apply le_of_mul_le_mul_right _ (b.decay_pos (c/2))
  rw [← b.decay_neg,← b.decay_add,neg_add_cancel,b.decay_zero]
  linarith [mul_le_mul_of_nonneg_left hc ht]

theorem Candidate.regions.growth (hr : regions C) (ht : transfer C) : returnGrowth C := by
  obtain ⟨c,hc,hh⟩ := hr.block ht C.time
  obtain ⟨_,_,hu⟩ := ht.uniform_gap
  have hg := ht.1.1
  refine ⟨c/2,C.D.amp+1+1,half_pos hc,by linarith [Arm.amp_nonneg hg.pos],
    uniformLarge_iff.mpr ?_⟩
  filter_upwards [hr.duration ht,hh,hu.eventually,budgets.quota C.J.closed,
    budgets.absorb C.J.closed hc 3,Arm.w_uniform hg.1 hg.pos C.J.closed]
      with b hb hx hG hq ha hP
  obtain ⟨hs,⟨x,hx'⟩,hm,i,hi⟩ := hb
  obtain ⟨y,hy⟩ := hs.1
  have hn : ¬ C.base x := hr.disjoint hq hx'
  have hT := (hs.positive hn).trans (hm x)
  have hl := hs.region_lower hT hm (hr.time hq) (b.decay_pos c).le hx'
    (fun j hj => ⟨fun k hk => ((hx j).2 hj k hk.le).1,((hx j).2 hj _ le_rfl).2 le_rfl⟩)
  have hh' := hs.upper (x := i) (fun j => (hm j).trans_eq hi.symm) hy 1
  rw [FinChain.hit_one,Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num] at hh'
  change C.wait hg.1 i * _ ≤ _ at hh'
  rw [hi] at hh'
  refine ⟨Arm.hits hg.1 (S := C.A₀) hs,
    Budget.lower_time (zero_le_one.trans hT) ha hl,
    Budget.upper_time (zero_le_one.trans hT) (hP i y) hh',fun ι => ?_⟩
  exact mul_pos ((half_pos (sub_pos.mpr ht.1.cycle)).trans_le (hG ι).2.2.2.2.1)
    (zero_lt_one.trans_le hT)

end Competing
