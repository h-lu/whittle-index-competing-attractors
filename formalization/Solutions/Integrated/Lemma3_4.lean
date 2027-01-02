module
public import Solutions.Integrated.Evaluation
public import Candidates.Passage

/-! Uniform modulus, finite computation and finite-grid estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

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
