module
public import Solutions.Lemma2_2

/-! A count event can be evaluated without encoding any initial law.
Within-state tie choices preserve its entire finite-horizon law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Alg Support
variable {d : ℕ} {D : Arm d} {A : RationalArm d} {b : Budget}

theorem Arm.visit_stationary {f : Pop d b → Move b} (hD : D.Stochastic)
    (hf : ∀ x, ordered x (f x)) (ι : Initial d b) :
    ∃ p, (labelledChain hD f).Balanced p ∧
      ∀ S : Counts d → Prop, D.μ b ι S = ∑ x, p x * (if S (counts x) then 1 else 0) := by
  let Q := labelledChain hD f
  obtain ⟨w,hw,hl⟩ := Q.occupation (fun x => (ι x).toReal)
    (fun _ => ENNReal.toReal_nonneg) (pmf_total ι)
  refine ⟨w,hw,fun S => ?_⟩
  let g := fun m => if S m then (1:ℝ) else 0
  have he : D.visitAverage b ι S = Q.mix (fun x => (ι x).toReal) (fun x => g (counts x)) := by
    ext n
    change (∑ k ∈ range n, D.expect (priority Fin.val) ι k (fun _ x => g (counts x))) / n = _
    simp_rw [← priority_test_eq D Fin.val_injective (respects_of_ordered hf) ι _ g]
    simp only [expect,chain_power hD,FinChain.mix,FinChain.avg,Q]
    rw [sum_comm]
    simp only [sum_div,mul_sum,mul_div_assoc]
  exact ((hl _).congr (congrFun he.symm)).limUnder_eq

theorem RationalArm.good.atom_pos (h : A.good) {m : Counts d} (hm : ValidCounts b m)
    (ι : Initial d b) : 0 < A.real.atom b ι m := by
  obtain ⟨p,hp,_,hμ⟩ := Arm.wip_stationary h.1 ι
  obtain ⟨x,hx⟩ := hm.lift
  rw [Arm.atom,(hμ _).1]
  apply sum_pos'
  · exact fun y _ => mul_nonneg (hp.1 y) (by split <;> norm_num)
  · refine ⟨x,mem_univ _,?_⟩
    simpa [hx] using (chain_positive h _).pos hp x

namespace Alg

structure Event extends Population where
  target : Counts d
  validTarget : ValidCounts b target

namespace Event
def data (p : Event) := (p.A.code,p.b.N,p.b.K,List.ofFn p.target)
def mdp (p : Event) : Problem (Pop p.d p.b) (Move p.b) where
  row := stepQ p.A
  reward x _ := if counts x = p.target then 1 else 0
  allowed := ordered

theorem valid (p : Event) : p.mdp.Valid :=
  let h := p.toPopulation.valid true
  ⟨h.inhabited,h.legal,h.pos,h.total⟩

theorem run : Runnable data (S := fun p => Pop p.d p.b) (A := fun p => Move p.b)
    (fun _ => popName) (fun _ => moveName) mdp := by
  have hA : PR data (fun p => p.A.code) := (PR.input data).fst
  have hN : PR data (fun p => p.b.N) := (PR.input data).snd.fst
  have hK : PR data (fun p => p.b.K) := (PR.input data).snd.snd.fst
  have hm : PR data (fun p => List.ofFn p.target) := (PR.input data).snd.snd.snd
  refine ⟨fun _ => popName_inj ..,hA.dim.enumPop hN,hN.enumMove hK,?_,?_,?_⟩
  · intro Y V _ v r x a y hr hx ha hy
    exact (hA.sub r hr).step (hN.sub r hr) hx ha hy
  · intro Y V _ v r x a hr hx _
    have hc := (hA.dim.sub r hr).countList (hN.sub r hr) hx
    have he : Test v (fun y => counts (x y) = (r y).target) :=
      (hc.eq (hm.sub r hr)).congr fun _ => List.ofFn_injective.eq_iff
    exact he.ite (.const 1) (.const 0)
  · intro Y V _ v r x a hr hx ha
    exact (hN.sub r hr).priority hx ha

theorem value (p : Event) {v : ℚ} {g : Pop p.d p.b → ℚ} (hv : p.mdp.Cert v g)
    (ι : Initial p.d p.b) : p.A.real.atom p.b ι p.target = v := by
  obtain ⟨f,hf,he,_⟩ := hv.selector
  obtain ⟨w,hw,hμ⟩ := Arm.visit_stationary p.good.1 (f := f) hf ι
  have ht := hw.gain (r := fun x => (p.mdp.reward x (f x) : ℝ))
    (h := fun x => (g x : ℝ)) (c := (v:ℝ)) (by
      intro i
      rw [he]
      simp only [mdp,cast_stepQ,FinChain.apply,Arm.labelledChain])
  rw [Arm.atom,hμ]
  refine Eq.trans (sum_congr rfl ?_) ht
  intro x _
  by_cases h : counts x = p.target <;> simp [mdp,h]

end Event

theorem atom_machine :
    ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ b : Budget,
      ∀ m, ValidCounts b m → ∃ v : ℚ, 0 < v ∧
        Prints c (A.code,b.N,b.K,List.ofFn m) (nameQ v) ∧ ∀ ι, A.real.atom b ι m = v := by
  obtain ⟨c,hc⟩ := Event.run.machine fun p => p.valid.complete
  refine ⟨c,fun d A h b m hm => ?_⟩
  let p : Event := ⟨⟨⟨d,A,h⟩,b⟩,m,hm⟩
  obtain ⟨v,g,hv,hp⟩ := hc p
  refine ⟨v,?_,hp,p.value hv⟩
  let ι : Initial d b := PMF.pure (fun _ => ⟨0,h.1.1⟩)
  exact Rat.cast_pos (K := ℝ) |>.mp ((h.atom_pos hm ι).trans_eq (p.value hv ι))

end Alg
end Competing
