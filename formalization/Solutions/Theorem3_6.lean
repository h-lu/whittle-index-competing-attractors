module
public import Solutions.Rates.Evaluation
public import Candidates.Rates

/-! The uniform stationary rate on the full audited domain. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing
namespace Alg.Rated
variable (p : Rated)

theorem continuous :
    ContinuousOn (fun t : ℝ × V p.d => p.A.real.rate t.1 t.2)
      (p.R.set ×ˢ {x | simplex x}) := by
  intro a ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := RatePack.complete p (div_pos hε (by norm_num : (0:ℝ)<8))
  have hd : 0 < (s.radius:ℝ) := Rat.cast_pos.mpr hs.radius_pos
  let f := fun t : ℝ × V p.d => |t.1-a.1| + tv t.2 a.2
  have hc : Continuous f := by unfold f tv; fun_prop
  have hh : f a < s.radius := by simpa [f] using hd
  filter_upwards [self_mem_nhdsWithin, (hc.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds hh))] with b hb he
  rw [Real.dist_eq]
  exact (hs.modulus hb.1 ha.1 hb.2 ha.2 he).trans_lt (by linarith)

theorem along_error {q} (hq : q ∈ p.R.set) {B : Sizes} (hB : along B q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ι m, ValidCounts (B n) m → gridError p.A.real q (B n) ι m ≤ ε := by
  obtain ⟨s,hs⟩ := RatePack.complete p he
  have hd : 0 < (s.δ:ℝ) := Rat.cast_pos.mpr hs.positive
  filter_upwards [hB.1.eventually (eventually_ge_atTop s.N),
    Metric.tendsto_nhds.mp hB.2 _ hd] with n hn hd'
  rw [Real.dist_eq] at hd'
  exact fun ι m hm => hs.apply hq hn hd' ι ⟨m,mem_countSet.mpr hm⟩

end Alg.Rated

theorem Solution.proves_theorem3_6 : Candidate.theorem3_6 := by
  obtain ⟨ap,hap⟩ := Alg.RateArg.program
  obtain ⟨md,hmd⟩ := Alg.RatePack.radiusProgram
  obtain ⟨bd,hbd⟩ := Alg.RatePack.program
  refine ⟨ap,md,bd,fun d A h R hR => ?_⟩
  let p : Alg.Rated := ⟨⟨d,A,h⟩,R,hR⟩
  refine ⟨p.continuous,⟨?_,?_⟩,?_,fun q hq =>
    ⟨fun _ hE _ hx => hE.rate_eq (hR.finite hq) h.1 h.pos hx,
     fun _ hy => Arm.rate_zero (hR.finite hq) h.1 h.pos hy,
     fun _ hB _ he => p.along_error hq hB he⟩⟩
  · exact fun q x η hq hx he => hap ⟨⟨p,η,he⟩,q,x,hq,hx⟩
  · intro η he
    obtain ⟨s,hs,hn⟩ := hmd ⟨p,η,he⟩
    change s.check p ((η/4:ℚ):ℝ) at hs
    refine ⟨s.radius,hs.radius_pos,hn,fun _ hq _ hq' _ _ hx hy ht => ?_⟩
    exact (hs.modulus hq hq' hx hy ht).trans (by push_cast; linarith)
  · intro η he
    obtain ⟨s,hs,hn⟩ := hbd ⟨p,η,he⟩
    change s.check p η at hs
    exact ⟨s.N,s.δ,hn,hs.guarantee⟩

end Competing
