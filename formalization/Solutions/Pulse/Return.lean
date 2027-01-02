module
public import Solutions.Pulse.Lift

/-! A subexponential bound on the worst wait to the base for the
unchanged trigger policy. Outside the gate it follows Whittle. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing

theorem FinChain.absorbing.switched {X : Type*} [Fintype X] {R Q : FinChain X}
    {B G : X → Prop} {D e : ℝ} {k : ℕ} (hr : R.absorbing B) (hq : Q.absorbing G)
    (hd : ∀ i, Q.duration G i ≤ D) (he : e ≤ 1/2) (he' : 0 ≤ e)
    (ha : ∀ i, G i → ¬ B i → R.inside k i B e)
    (hw : ∀ i, ¬G i → ∀ g, R.T g i = Q.T g i) (i : X) :
    R.duration B i ≤ 2*(k+D) := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (R.duration B) ⟨i,mem_univ i⟩
  have h0 := hr.nonneg x
  have hv (j) (hj : G j) : R.duration B j ≤ k + R.duration B x * e := by
    by_cases hb : B j
    · rw [hr.zero hb];positivity
    have hu := (ha j hj hb).upper (f := R.duration B) (c := 0) h0 (fun y hy => (hr.zero hy).le)
      (fun y => by simpa using hx y (mem_univ _))
    linarith [drift_upper hr.step j k]
  have ht := hq.majorize (K := 1) hv (fun j hj => by
    rw [← hw j hj];exact sub_le_iff_le_add.mp (hr.step _)) x
  exact (hx i (mem_univ _)).trans (by linarith [hd x,mul_le_mul_of_nonneg_left he h0])

theorem budgets.switched (S : Set ℝ) {e : ℝ} (he : 0 < e) (k : ℕ) :
    ∀ᶠ b in budgets S, 2*((k:ℝ)+b.decay (-(e/2))) ≤ b.decay (-e) := by
  filter_upwards [(exponential S (half_pos he)).eventually (eventually_ge_atTop (k+4:ℝ))]
    with b hb
  rw [← b.decay_neg] at hb
  have heq : b.decay (-e) = b.decay (-(e/2))^2 := by
    rw [sq,← b.decay_add];congr 1;ring
  rw [heq]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace Candidate.pulse
variable {d : ℕ} {C : Construction d} {e : ℝ}

theorem durations (hp : pulse C) (ht : transfer C) (hr : regions C)
    (ha : C.allEntrances) (he : 0 < e) :
    ∀ᶠ b in budgets C.J.closed, (C.bChain ht.1.1.1 b).absorbing C.base ∧
      ∀ x, (C.bChain ht.1.1.1 b).duration C.base x ≤ b.decay (-e) := by
  obtain ⟨n,c,hc,hh⟩ := hp.block ht.1.1.1
  filter_upwards [ha.durations ht hr hp (half_pos he),hh,hr.grid,
    budgets.switched C.J.closed he (n+1),
    (budgets.decay C.J.closed hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with b hgate hb hg hu hsmall
  have hv : (C.bChain ht.1.1.1 b).absorbing C.base :=
    ⟨hg.1,Arm.kernel_pos ht.1.1.1 ht.1.1.pos (C.bLegal b)⟩
  refine ⟨hv,fun x => (hv.switched hgate.1 hgate.2 hsmall.le (b.decay_pos _).le
    (k := n+1) ?_ ?_ x).trans hu⟩
  · intro i hi hn
    rw [FinChain.inside,pow_succ',mul_apply_eq_comp]
    exact hb C.bRule (C.bLegal b) C.bWhittle i (hi.resolve_left hn)
  intro i hi
  exact C.bOther _ (fun h => hi (Or.inr h))

end Candidate.pulse
end Competing
