module
public import Solutions.Recovery.Slope
public import Solutions.Recovery.Large

/-! Uniform upper and lower lines for the frontier, with the same critical
scale for unrestricted and rationed interventions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {b : Budget} {ι : Initial d b} {h : Bias d}
  {ε : ℝ}

theorem biasValues.bounds {x : Counts d} (hx : ValidCounts b x) (h : Bias d) :
    sInf (biasValues b h) ≤ h x ∧ h x ≤ sSup (biasValues b h) := by
  have hf : (biasValues b h).Finite := by
    refine ((countSet d b).finite_toSet.image h).subset ?_
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,mem_countSet.mpr hy,rfl⟩
  exact ⟨csInf_le hf.bddBelow ⟨x,hx,rfl⟩,le_csSup hf.bddAbove ⟨x,hx,rfl⟩⟩

theorem Construction.advantage_upper (hg : C.arm.good) (ι : Initial d b) (h : Bias d)
    {x a : Counts d} (hx : Feasible b x a) :
    C.advantage ι h x a ≤ span b h + (C.Vstar - C.D.wValue b ι) := by
  have ht : sInf (biasValues b h) ≤ C.D.pushBias h x a := by
    calc
      _ = ∑ y : Draws x a, C.D.drawWeight y * sInf (biasValues b h) := by
        rw [← sum_mul,Arm.draw_total hg.1,one_mul]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (biasValues.bounds (destinations_valid hx y) h).1 (Arm.draw_nonneg hg.1 y)
  have hc : 0 ≤ C.D.countCost b x a := div_nonneg (sum_nonneg fun i _ =>
    sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (Arm.slack_nonneg hg.1 hg.standard.2.1 ..))
    b.N_real.le
  unfold advantage span
  linarith [(biasValues.bounds hx.1 h).2]

namespace Candidate

theorem transfer.scale_large (ht : transfer C) (hr : returnGrowth C) (M : ℝ) :
    ∀ᶠ b in budgets C.J.closed, ∀ ι, M ≤ C.scale b ι := by
  obtain ⟨c,_,hc,_,hh⟩ := hr
  obtain ⟨_,_,hu⟩ := ht.uniform_gap
  have hp := half_pos (sub_pos.mpr ht.1.cycle)
  filter_upwards [hh.eventually,hu.eventually,(budgets.exponential C.J.closed hc).eventually
    (eventually_ge_atTop (M / ((C.cycleCost-1)/2)))] with b hb hn hh'
  intro ι
  exact ((div_le_iff₀' hp).mp (hh'.trans hb.2.1)).trans
    (mul_le_mul_of_nonneg_right (hn ι).2.2.2.2.1 ((exp_pos _).le.trans hb.2.1))

theorem transfer.line_upper (ht : transfer C) (hr : returnGrowth C) (hs : biasEnds C)
    (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ x a, Feasible b x a → C.advantage ι h x a ≤ (1+ε) * C.scale b ι := by
  obtain ⟨_,_,hu⟩ := ht.uniform_gap
  filter_upwards [hu.eventually,(hs _ (half_pos he)).eventually,
    ht.scale_large hr (C.cycleCost / (ε/2))] with b hb hv hm
  intro ι h hh x a hx
  have hl := (abs_le.mp (hv.2 ι h hh).1).2
  have hk := (div_le_iff₀' (half_pos he)).mp (hm ι)
  refine (Construction.advantage_upper ht.1.1 ι h hx).trans ?_
  linarith [(hb ι).2.2.2.2.1,ht.1.cycle]

theorem pulse.line_lower (hp : pulse C) (hd : dropOnTrigger C) (he : 0 < ε) :
    ∀ᶠ b in budgets C.J.closed, ∀ (ι : Initial d b) h, C.poisson ι h →
      ∀ (p : Past d b) x, ∀ a ∈ (C.triggered p x).support, intervention x a →
        (1-ε)*C.scale b ι ≤ C.advantage ι h (counts x) (activeCounts x a) := by
  filter_upwards [(hd ε he).eventually,budgets.quota C.J.closed] with b hb hq
  intro ι h hh p x a ha hi
  rw [C.triggered_eq,Support.deterministic,PMF.support_pure,Set.mem_singleton_iff] at ha
  subst a
  have hx := (hp.changes hq x).mp hi
  rw [C.action_def hx]
  linarith [(abs_le.mp (hb ι h hh _ (counts_valid x) hx)).1]

end Candidate
end Competing
