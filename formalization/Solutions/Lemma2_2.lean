module
public import Solutions.Algorithms.Population

/-! Rational finite values for positive arms, with one selector valid at all starts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset
namespace Competing
open Support
namespace Alg.Population
variable (p : Population) {v : ℚ} {h : Pop p.d p.b → ℚ}

theorem hard_value (hv : (p.mdp false).Cert v h) (ι : Initial p.d p.b) :
    p.A.real.hard p.b ι = v := by
  obtain ⟨f,_,he,hu⟩ := hv.selector
  simp only [mdp,cast_payQ,cast_stepQ,Bool.false_eq_true,↓reduceIte] at he hu
  have ht (x : Pop p.d p.b) (a) : ∑ y, p.A.real.step x a y * v = (v:ℝ) :=
    by rw [← sum_mul,Arm.step_total p.good.1,one_mul]
  have hb : p.A.real.BellmanBounds f (fun _ => (v:ℝ)) (fun x => (h x : ℝ)) :=
    ⟨fun x => ht x _,he,fun x a => ⟨(ht x a).le,hu x a trivial⟩⟩
  exact (tendsto_nhds_unique (hb.hard_limit p.good.1 ι) (hb.attained p.good.1 ι)).trans
    (pmf_const ι _)

theorem priority_value (hv : (p.mdp true).Cert v h) (ι : Initial p.d p.b) :
    p.A.real.wValue p.b ι = v := by
  obtain ⟨f,hf,he,_⟩ := hv.selector
  simp only [mdp,cast_payQ,cast_stepQ,↓reduceIte] at he hf
  obtain ⟨w,hw,ht⟩ := Arm.stationary_reward p.good.1 f ι
  have hv' := hw.gain (r := fun x => p.A.real.reward x (f x)) (h := fun x => (h x : ℝ)) he
  have hπ := Arm.priority_cesaro p.good.1 Fin.val_injective (respects_of_ordered hf) ι
  exact (tendsto_nhds_unique hπ ht).trans hv'

end Alg.Population
open Alg

theorem Alg.priority_machine :
    ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ b : Budget, ∃ v : ℚ,
      Prints c (A.code,b.N,b.K) (nameQ v) ∧ ∀ ι, A.real.wValue b ι = v := by
  obtain ⟨c,hc⟩ := Population.machine true
  refine ⟨c,fun d A h b => ?_⟩
  let p : Population := ⟨⟨d,A,h⟩,b⟩
  obtain ⟨v,_,hv,hv'⟩ := hc p
  exact ⟨v,hv',p.priority_value hv⟩

theorem Solution.proves_lemma2_2 : Candidate.lemma2_2 := by
  obtain ⟨c,hc⟩ := Population.machine false
  obtain ⟨s,hs⟩ := charged_machine
  refine ⟨c,s,fun d A h => ⟨fun b => ?_,hs d A h⟩⟩
  let p : Population := ⟨⟨d,A,h⟩,b⟩
  obtain ⟨v,_,hv,hv'⟩ := hc p
  obtain ⟨f,g,_,_,hf,hb⟩ := Arm.count_bounds h.1 b
  refine ⟨v,f,g,hv',hf,fun ι => ⟨p.hard_value hv ι,?_⟩⟩
  rw [← p.hard_value hv ι]
  exact hb.hard_limit h.1 ι

end Competing
