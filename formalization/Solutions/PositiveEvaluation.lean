module
public import Solutions.Algorithms.Atom
public import Solutions.Algorithms.LPTest

/-! Complete the three exact evaluations required in the model checks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
namespace Alg

structure Quota extends Instance where
  q : ℚ
  pos : 0 < q
  lt : q < 1

namespace Quota

def data (p : Quota) := (p.A.code,nameQ p.q)
def charged (p : Quota) (ν : ℚ) : Charged := ⟨p.toInstance,ν⟩

abbrev Witness := List ℚ × ℚ × Runnable.Table

def checks (p : Quota) (w : Witness) : Prop :=
  let z := primal p.d w.1
  let M := (p.charged w.2.1).mdp
  feasibleQ p.A p.q z ∧ M.Cert w.2.2.1 (lookup Fin.val w.2.2.2) ∧
    payoffQ p.A z = w.2.2.1 + w.2.1 * p.q

def answer (p : Quota) (w : Witness) := nameQ (payoffQ p.A (primal p.d w.1))

theorem complete (p : Quota) : ∃ w, p.checks w := by
  have hq : (p.q:ℝ) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by exact_mod_cast p.pos,by exact_mod_cast p.lt⟩
  obtain ⟨z,ν,hz,he⟩ := p.good.rat_primal_dual hq
  obtain ⟨v,g,hg⟩ := (p.charged ν).valid.complete
  obtain ⟨l,hl⟩ := primal_exists z
  obtain ⟨m,hm⟩ := represent (Fin.val_injective (n := p.d)) g
  refine ⟨(l,ν,v,m),?_⟩
  simp only [checks,hl]
  refine ⟨(feasible_cast ..).mpr hz,hm.symm ▸ hg,?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add,Rat.cast_mul,he]
  exact congrArg (· + (ν:ℝ) * p.q) ((p.charged ν).gain hg)

theorem sound (p : Quota) (w : Witness) (hw : p.checks w) :
    p.A.real.relaxed p.q = (payoffQ p.A (primal p.d w.1) : ℝ) := by
  obtain ⟨hz,hcert,hval⟩ := hw
  have hn : (p.A.real.gh (w.2.1:ℝ)).1 = w.2.2.1 := (p.charged _).gain hcert
  rw [cast_payoff]
  exact (Arm.dual_optimum p.good.1 p.good.standard.2.1 ((feasible_cast ..).mp hz)
    w.2.1 (by rw [← cast_payoff,hval,Rat.cast_add,Rat.cast_mul,hn])).1.symm

abbrev trial := pairInput (W := Witness) data

theorem verified : Test trial (fun x => checks x.1 x.2) := by
  have h := PR.input trial
  have ha : PR trial (fun p => p.1.A.code) := h.fst.fst
  have hq : PR trial (fun p => p.1.q) := h.fst.snd.unname
  have hh := h.snd
  let r := fun x : Quota × Witness => x.1.charged x.2.2.1
  have hm : PR trial (fun x => (r x).data) := ha.pair hh.snd.fst.qname
  exact (ha.feasLP hq hh.fst).and ((Charged.run.check r hm hh.snd.snd).and
    ((ha.payLP hh.fst).eq (hh.snd.snd.fst.add (hh.snd.fst.mul hq))))

theorem output : PR trial (fun x => answer x.1 x.2) := by
  have ha : PR trial (fun p => p.1.A.code) := (PR.input trial).fst.fst
  exact (ha.payLP (PR.input trial).snd.fst).qname

end Quota

theorem lp_machine :
    ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
      ∀ q : ℚ, 0 < q → q < 1 → ∃ v : ℚ,
        Prints c (A.code,nameQ q) (nameQ v) ∧ A.real.relaxed q = v := by
  obtain ⟨c,hc⟩ := terminating (u := Quota.data) Quota.checks Quota.answer
    Quota.verified Quota.output Quota.complete
  refine ⟨c,fun d A h q hq hq' => ?_⟩
  let p : Quota := ⟨⟨d,A,h⟩,q,hq,hq'⟩
  obtain ⟨w,hw,hv⟩ := hc p
  exact ⟨_,hv,p.sound w hw⟩

end Alg

theorem Solution.proves_positiveEvaluation : Candidate.positiveEvaluation := by
  obtain ⟨cp,hp⟩ := Alg.priority_machine
  obtain ⟨ca,ha⟩ := Alg.atom_machine
  obtain ⟨cl,hl⟩ := Alg.lp_machine
  exact ⟨cp,ca,cl,fun d A h =>
    ⟨h.standard,hl d A h,fun b => ⟨hp d A h b,ha d A h b⟩⟩⟩

end Competing
