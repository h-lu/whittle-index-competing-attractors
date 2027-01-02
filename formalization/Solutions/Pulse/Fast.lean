module
public import Solutions.Pulse.Return

/-! Exponentially small loss under the stationary trigger rule on J,
then the entire recovery statement from the common geometric inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real Function
open scoped Classical
namespace Competing
variable {d : ℕ} {C : Construction d} {b : Budget} {c : ℝ}

theorem budgets.fast (S : Set ℝ) (hc : 0 < c) (K : ℝ) (hk : 0 ≤ K) :
    ∀ᶠ b in budgets S, K * ((1 + b.decay (-(c/2))) * b.decay c) ≤ exp (-(c/4)*b.N) := by
  filter_upwards [absorb S (half_pos hc) (2*K)] with b hb
  have he : b.decay (-(c/2))*b.decay c = b.decay (c/2) := by
    rw [← b.decay_add];congr 1;ring
  rw [add_mul,he,one_mul]
  rw [show -(c/4)*(b.N:ℝ) = -(b.N:ℝ)*(c/2/2) by ring]
  change _ ≤ b.decay (c/2/2)
  linarith [mul_le_mul_of_nonneg_left (b.decay_anti.antitone (half_lt_self hc).le) hk]

namespace Candidate.pulse

theorem contained (hp : pulse C) (ht : transfer C) (hr : regions C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in budgets C.J.closed, ∀ i : Cell d b, C.base i →
      ∀ n ∈ Set.Icc C.time (C.time+C.time),
        (C.bChain ht.1.1.1 b).inside n i C.base (b.decay c) := by
  obtain ⟨r,hr',hr'',hs⟩ := hr.margin ht.1.1.1
  obtain ⟨u,hu,_,c,hc,hh⟩ := Arm.track ht.1.1.1 C.J.closed (C.time+C.time) hr'
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,budgets.quota C.J.closed] with b hb hq
  intro i hi n hn
  have hagr : agrees C.D C.bRule (C.time+C.time) (Cell.pt i) r (b := b) := by
    intro j _ y hy
    apply C.bWhittle
    intro hm
    have hv := hs _ hq _ (hp.inside hq hm) 0 _ (hr.stay hq hi j)
    rw [iterate_zero_apply,tv_symm] at hv
    exact hv.not_gt hy
  have hv := hb _ (C.bLegal b) _ hagr i (by rwa [Cell.near,tv_self]) _ hn.2
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le hn.1
  rw [he,Nat.add_comm,iterate_add_apply,hr.land hq hi,iterate_fixed (ht.fixed hq).2.2.2,
    ← Nat.add_comm,← he] at hv
  exact hv.mono (fun j hj => ⟨j.simplex,(le_of_lt hj).trans hr''⟩) le_rfl

theorem charge (hp : pulse C) (ht : transfer C) (hr : regions C) (hq : b.alpha ∈ C.J.closed)
    (i : Cell d b) :
    C.D.countCost b i.val (C.bRule i) ≤ C.K * FinChain.miss C.base i := by
  rw [FinChain.miss]
  split
  next hi =>
    have hh := ((hr.2.2.2.1 _ hq).2.2.2.2.2.1 _ hi).2.2.2
    have hn : ¬C.marker i := fun hy => hr.disjoint hq (hp.inside hq hy) hi
    rw [C.bWhittle _ hn,mul_zero]
    change C.wCost i ≤ _
    rw [C.wCost_eq]
    exact (Arm.Tight.zero hh i.simplex).le
  rw [mul_one]
  exact (Construction.cost ht.1.1 (C.bLegal b i)).2

theorem fast (hp : pulse C) (ht : transfer C) (hr : regions C)
    (hp' : prices C) (ha : C.allEntrances) : fastTrigger C := by
  obtain ⟨c,hc,hh⟩ := hp.contained ht hr
  refine ⟨c/4,by positivity,uniformLarge_iff.mpr ?_⟩
  filter_upwards [hh,hp.durations ht hr ha (half_pos hc),budgets.quota C.J.closed,
    budgets.fast C.J.closed hc C.K C.K_pos.le] with b hb hv hq hsmall
  obtain ⟨μ,hm,he⟩ := Construction.bLoss ht.1.1 hp' b
  have hle := hv.1.leakage hm (hr.time hq) (b.decay_pos _).le (b.decay_pos _).le hv.2 hb
  intro ι
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hle C.K_pos.le).trans hsmall)
  rw [mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hp.charge ht hr hq i) (hm.1 i)).trans_eq
    (mul_left_comm ..)

end Candidate.pulse

theorem Candidate.transfer.recovery_all (ht : transfer C) (hp : prices C) (hr : regions C)
    (hpulse : pulse C) (ha : C.allEntrances) : recovery C ∧ recoveryLemmas C := by
  have hs := hr.endpoints ht hp hpulse ha
  exact ht.recover hp hr hpulse (hr.growth ht) hs (hpulse.drop ht hr hs)
    (hpulse.fast ht hr hp ha)

end Competing
