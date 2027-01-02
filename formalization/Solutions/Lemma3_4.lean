module
public import Solutions.Passage.Evaluation
public import Candidates.Passage

/-! Uniform modulus, finite computation and finite-grid estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem Arm.passage_continuous {d : ℕ} {D : Arm d} {R : Domain d} (hD : D.Stochastic)
    (hP : D.positive) (hR : R.valid D) :
    ContinuousOn (fun p : ℝ × V d × V d => D.passage p.1 p.2.1 p.2.2)
      (R.set ×ˢ ({x | simplex x} ×ˢ {x | simplex x})) := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w,hw⟩ := Alg.PassPack.complete hR hD (half_pos hε)
  have hd : 0 < (w.δ:ℝ) := hw.2.2.2.2.1.2.1
  let f := fun a : ℝ × V d × V d => changeSize a.1 p.1 a.2.1 a.2.2 p.2.1 p.2.2
  have hc : Continuous f := by unfold f changeSize tv; fun_prop
  have hh : f p < w.δ := by simpa [f,changeSize,tv_self] using hd
  filter_upwards [self_mem_nhdsWithin, (hc.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds hh))] with a ha he
  rw [Real.dist_eq]
  exact (hw.modulus hD hP hR ha.1 hp.1 ha.2.1 ha.2.2 hp.2.1 hp.2.2
    (le_of_lt he)).trans_lt (half_lt_self hε)

theorem Solution.proves_lemma3_4 : Candidate.lemma3_4 := by
  obtain ⟨ap,hap⟩ := Alg.PassArg.program
  obtain ⟨md,hmd⟩ := Alg.PassPack.modulusProgram
  obtain ⟨bd,hbd⟩ := Alg.PassPack.program
  refine ⟨ap,md,bd,fun d A h R hR => ?_⟩
  let p : Alg.Rated := ⟨⟨d,A,h⟩,R,hR⟩
  refine ⟨Arm.passage_continuous h.1 h.pos hR,⟨?_,?_⟩,?_,
    fun q hq _ hx => (hR.finite hq).min_zero h.1 h.pos hx⟩
  · exact fun q x y η hq hx hy he => hap ⟨⟨p,η,he⟩,q,x,y,hq,hx,hy⟩
  · intro η he
    obtain ⟨w,hw,hn⟩ := hmd ⟨p,η,he⟩
    change w.check A.real R η at hw
    exact ⟨w.δ,(hw.bound h.1 h.pos hR).2.1,hn,fun _ hq _ hq' _ _ _ _ hx hy hx' hy' hs =>
      hw.modulus h.1 h.pos hR hq hq' hx hy hx' hy' (le_of_lt hs)⟩
  · intro η he
    obtain ⟨w,hw,hn⟩ := hbd ⟨p,η,he⟩
    change w.check A.real R η at hw
    exact ⟨w.n,w.N,w.γ,w.δ,hn,hw.bound h.1 h.pos hR⟩

end Competing
