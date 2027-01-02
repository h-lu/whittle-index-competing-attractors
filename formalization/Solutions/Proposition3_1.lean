module
public import Candidates.Rates
public import Solutions.Algorithms.Mesh
public import Solutions.PositiveEvaluation

/-! Proposition 3.1. The input consists of the arm code and the quota.
Exhaustive search discovers a list, a radius, a mesh and a relation.
The period and the size of the recurrent set are unbounded in the search. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace Alg.Discovery

abbrev Witness := ℕ × List ℚ × ℚ × ℕ × List ℚ

def test (p : Quota) (w : Witness) : Prop :=
  let a := sitesR p.d w.1 w.2.1
  let r := (w.2.2.1:ℝ)
  let n := w.2.2.2.1
  p.A.real.frame p.q r a ∧ p.A.real.mesh p.q r a n (links p.d (n+1) w.2.2.2.2)

def answer (p : Quota) (w : Witness) := (List.ofFn (siteTable p.d w.1 w.2.1)).map vecCode

abbrev trial := pairInput (W := Witness) Quota.data

theorem checked : Test trial (fun x => test x.1 x.2) := by
  have h := PR.input trial
  have ha : PR trial (fun x => x.1.A.code) := h.fst.fst
  have hq : PR trial (fun x => x.1.q) := h.fst.snd.unname
  have hw := h.snd
  have hr := hw.snd.snd.fst.qr
  exact (ha.frame hq.qr hr hw.fst hw.snd.fst).and
    (ha.mesh hq.qr hr hw.fst hw.snd.fst hw.snd.snd.snd.fst hw.snd.snd.snd.snd)

theorem output : PR trial (fun x => answer x.1 x.2) := by
  have h := PR.input trial
  have ha : PR trial (fun x => x.1.A.code) := h.fst.fst
  exact ha.dim.siteNames h.snd.fst h.snd.snd.fst

theorem quota (p : Quota) : (p.q:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by exact_mod_cast p.pos.le,by exact_mod_cast p.lt.le⟩

theorem sound (p : Quota) (w : Witness) (hw : test p w) :
    p.A.real.finiteChain p.q ∧ siteAnswer p.A.real p.q (List.ofFn (siteTable p.d w.1 w.2.1)) := by
  have he := hw.1.exact p.good.1 (quota p) (hw.2.sound p.good.1)
  refine ⟨(Set.finite_range (sitesR p.d w.1 w.2.1)).subset ?_,
    List.nodup_ofFn.mpr ?_,fun x => (he x).trans ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (he x).mp hx
    exact ⟨i,hi.symm⟩
  · intro i j hij
    exact hw.1.inj (congrArg realVec hij)
  · simp only [List.mem_ofFn,sitesR]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩

theorem complete (p : Quota) (h : p.A.real.finiteChain p.q) : ∃ w, test p w := by
  obtain ⟨k,a,ha,hc⟩ := RationalArm.enumeration p.good.1 (quota p) h
  obtain ⟨r,hr⟩ := h.frame p.good.1 ha hc
  obtain ⟨n,R,hR⟩ := Arm.mesh.complete p.good.1 hr.1 (q := (p.q:ℝ)) (fun x => (hc x).mp)
  obtain ⟨l,hl⟩ := site_exists a
  obtain ⟨w,hw⟩ := links_exists R
  refine ⟨(k,l,r,n,w),?_⟩
  have hs : sitesR p.d k l = (fun i => realVec (a i)) := by unfold sitesR; rw [hl]
  simp only [test,hs,hw]
  exact ⟨hr,hR⟩

end Alg.Discovery
open scoped Alg

theorem Solution.proves_proposition3_1 : Candidate.proposition3_1 := by
  refine ⟨fun _ _ h _ _ hf => hf.phase h.1,?_⟩
  obtain ⟨c,hc⟩ := Alg.search (u := Alg.Quota.data) Alg.Discovery.test Alg.Discovery.answer
    Alg.Discovery.checked Alg.Discovery.output
  refine ⟨c,fun d A h q hq hq' => ?_⟩
  let p : Alg.Quota := ⟨⟨d,A,h⟩,q,hq,hq'⟩
  refine ⟨(hc p).1.trans ⟨fun ⟨w,hw⟩ => (Alg.Discovery.sound p w hw).1,
    Alg.Discovery.complete p⟩,fun hh => ?_⟩
  obtain ⟨w,hw,hv⟩ := (hc p).2 hh
  exact ⟨_,hv,(Alg.Discovery.sound p w hw).2⟩

end Competing
