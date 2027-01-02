module
public import Solutions.Pulse.Landing

/-! One exact pulse advantage. Only the first update is swapped in
the expectation of the bias. The subsequent comparison uses Whittle. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset Real
open scoped Classical
namespace Competing
open Candidate

theorem FinChain.mixed {X : Type*} [Fintype X] {Q R : FinChain X} {S : X → Prop}
    {x : X} {g : X → ℝ} {n : ℕ} {M K e a : ℝ}
    (hh : R.T ((Q.T^n) (miss S)) x ≤ e)
    (ha : 0 ≤ a) (hm : 0 ≤ M) (hf : ∀ i, |g i - Q.T g i| ≤ K)
    (hb : ∀ i, |g i| ≤ M) (hs : ∀ i, S i → |g i| ≤ a) :
    |R.T g x| ≤ n*K + a + M*e := by
  have he : (fun i => |g i|) ≤ (fun _ => a) + M • miss S := by
    intro i
    by_cases hi : S i
    · simpa [miss,hi] using hs i hi
    simpa [miss,hi] using (hb i).trans (le_add_of_nonneg_left ha)
  have ht : (fun i => |g i|) ≤ (fun _ => n*K) + (Q.T^n) ((fun _ => a) + M • miss S) := by
    intro i
    rw [Pi.add_apply]
    have h₁ := (Q.abs_pow_T g n i).trans (Q.pow_mono he n i)
    linarith [drift_abs hf i n,abs_sub_abs_le_abs_sub (g i) ((Q.T^n) g i)]
  have h₂ := R.abs_pow_T g 1 x
  rw [pow_one] at h₂
  refine (h₂.trans (R.mono ht x)).trans ?_
  rw [map_add,map_add,map_smul,pow_const,map_add,map_smul,R.const,R.const,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hm)

variable {d : ℕ} {C : Construction d} {ε : ℝ}

theorem Candidate.regions.time_large (hr : regions C) (ht : transfer C) (he : 0 < ε) (M : ℝ) :
    ∀ᶠ b in budgets C.J.closed, M ≤ ε*C.T₀ b := by
  obtain ⟨c,_,hc,_,hh⟩ := hr.growth ht
  filter_upwards [hh.eventually,(budgets.exponential C.J.closed hc).eventually
    (eventually_ge_atTop (M/ε))] with b hb hv
  exact (div_le_iff₀' he).mp (hv.trans hb.2.1)

theorem Candidate.pulse.drop (hp : pulse C) (ht : transfer C) (hr : regions C)
    (hs : biasEnds C) : dropOnTrigger C := by
  intro ε he
  have hv := half_pos (sub_pos.mpr ht.1.cycle)
  let a := ε * ((C.cycleCost-1)/2) / 4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n,c,hc,hh⟩ := hp.block ht.1.1.1
  have hu := (budgets.decay C.J.closed hc).const_mul (1+C.K)
  rw [mul_zero] at hu
  apply uniformLarge_iff.mpr
  filter_upwards [hh,hr.global ht,(hs a ha).eventually,ht.coefficients,budgets.quota C.J.closed,
    hu.eventually (gt_mem_nhds ha),hr.time_large ht ha (n*C.K + C.K),hr.duration ht]
    with b hb hglob he' hcoef hq hsmall htime hwait
  intro ι h hz m hm htr
  let x : Cell d b := ⟨m,mem_countSet.mpr hm⟩
  have hT := (hwait.1.nonneg x).trans (hwait.2.2.1 x)
  have hh' := hb whittle (legalW d b) (fun _ _ => rfl) x htr
  rw [Arm.kernel_W] at hh'
  have hk := C.K_pos
  have ha' := (hcoef ι).1
  have hm' := FinChain.mixed hh' (mul_nonneg ha.le hT)
    (mul_nonneg (by positivity : 0 ≤ 1+C.K) hT) (hz.control ht.1.1 ha') (hglob ι h hz)
    (fun i hi => ((he'.2 ι h hz).2 i.val i.valid).1 hi)
  rw [C.bHere _ (x := x) htr] at hm'
  have hs' := ((he'.2 ι h hz).2 m hm).2 (hp.inside hq htr) |>.2
  have he'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoef ι).2.1 hT) he.le
  change ε * (_ * C.T₀ b) ≤ ε * C.scale b ι at he''
  have hcost := Construction.cost (C := C) ht.1.1 (hm.byRank_feasible C.pulse_inj)
  change |h m - C.D.pushBias h m (byRank b C.pulseRank m) + C.avg ι -
    C.D.countCost b m (byRank b C.pulseRank m) - C.scale b ι| ≤ ε*C.scale b ι
  change |C.D.pushBias h m (byRank b C.pulseRank m)| ≤ _ at hm'
  have hdec := mul_le_mul_of_nonneg_right hsmall.le hT
  unfold a at *
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hs',abs_le.mp hm',
    ha'.1,ha'.2,hcost.1,hcost.2,htime,hdec,he''])

end Competing
