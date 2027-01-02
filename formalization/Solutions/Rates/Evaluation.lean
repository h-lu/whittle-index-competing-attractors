module
public import Solutions.Rates.Modulus

/-! Certified evaluation of the field. The finite Bellman table is for
the actual WIP chain with the target count event as its reward. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing.Alg

structure RateArg extends Query where
  q : ℚ
  x : QVec d
  hq : (q:ℝ) ∈ R.set
  hx : simplex (realVec x)

namespace RateArg

def name (p : RateArg) := (p.input,nameQ p.q,vecCode p.x,nameQ p.η)

abbrev Ticket := RatePack × (ℕ × ℕ) × Runnable.Table × ℕ × ℚ
abbrev trial := pairInput (W := Ticket) name
def event (p : RateArg) {b : Budget} (x : Pop p.d b) : Event :=
  ⟨⟨p.toInstance,b⟩,counts x,counts_valid x⟩

def test (p : RateArg) (s : Ticket) :=
  let (w,r,t,m,v) := s
  let b := Budget.fromPair r
  RatePack.ok p.toQuery w ∧ w.N ≤ b.N ∧ |b.alpha-p.q| < w.δ ∧
    logCheck t.1 ((p.η/4:ℚ):ℝ) m v ∧
    ∃ x : Pop p.d b, tv (realVec p.x) (proportions b (counts x)) ≤ w.δ ∧
      (p.event x).mdp.Cert t.1 (lookup popName t.2)

def value (s : Ticket) := s.2.2.2.2 / (Budget.fromPair s.2.1).N

theorem tested : Test trial (fun t => test t.1 t.2) := by
  have h := PR.input trial
  have hi : PR trial (fun t => t.1.input) := h.fst.fst
  have hu : PR trial (fun t => rateInput t.1.A t.1.R) := hi
  have ha := hu.ratePair.fst
  have hd := ha.dim
  have hq : PR trial (fun t => t.1.q) := h.fst.snd.fst.unname
  have hx : VR trial (fun t => realVec t.1.x) := hd.vr h.fst.snd.snd.fst
  have he : PR trial (fun t => t.1.η) := h.fst.snd.snd.snd.unname
  have he' := (he.div (PR.const 4)).qr
  have hw := h.snd.fst
  have hr := h.snd.snd.fst.fromPair
  have ht := h.snd.snd.snd.fst
  have hm := h.snd.snd.snd.snd.fst
  have hv := h.snd.snd.snd.snd.snd
  have hδ := hw.rateD.qr
  unfold test
  refine (hi.rateCheck he' hw).and ((hw.rateN.nle hr.1).and
    ((((hr.1.alpha hr.2).minus hq.qr).abs.lt hδ).and
      ((ht.fst.logCheck he' hm hv).and ?_)))
  apply (hd.enumPop hr.1).ex
  intro Y U _ u s x hs hX
  have hn := hr.1.sub s hs
  have hk := hr.2.sub s hs
  have hd' := hd.sub s hs
  exact (((hx.sub s hs).tv (hd'.proportions hn hX)).le (hδ.sub s hs)).and
    (Event.run.check (fun i => (s i).1.event (x i))
      ((ha.sub s hs).pair (hn.pair (hk.pair (hd'.countList hn hX)))) (ht.sub s hs))

theorem out : PR trial (fun t => nameQ (value t.2)) := by
  have h := (PR.input trial).snd.snd
  exact (h.snd.snd.snd.div h.fst.fromPair.1.rat).qname

theorem complete (p : RateArg) : ∃ s, test p s := by
  obtain ⟨w,hw⟩ := RatePack.has p.toQuery
  unfold RatePack.ok at hw
  obtain ⟨b,hN,hq,hd⟩ := Budget.close (p.valid.inside p.hq) (Rat.cast_pos.mpr hw.positive) w.N p.d
  obtain ⟨r,rfl⟩ := b.has_pair
  obtain ⟨x,hx⟩ := p.hx.roundPop (Budget.fromPair r)
  let z := p.event x
  obtain ⟨v,g,hg⟩ := z.valid.complete
  obtain ⟨l,hl⟩ := represent (Event.run.inj z) g
  have hp : 0 < (v:ℝ) := (z.good.atom_pos z.validTarget (z.initial z.b)).trans_eq
    (z.value hg (z.initial z.b))
  obtain ⟨m,u,hu⟩ := logCheck.complete hp
    (Rat.cast_pos.mpr (div_pos p.pos (by norm_num : (0:ℚ)<4)))
  refine ⟨(w,r,(v,l),m,u),hw,hN,hq,hu,x,?_,?_⟩
  · linarith [tv_nonneg (realVec p.x) (proportions (Budget.fromPair r) (counts x))]
  · change z.mdp.Cert v (lookup popName l)
    rwa [hl]

theorem sound (p : RateArg) (s : Ticket) (h : test p s) :
    |(value s:ℝ) - p.A.real.rate p.q (realVec p.x)| ≤ p.η := by
  obtain ⟨w,r,t,m,v⟩ := s
  obtain ⟨hw,hN,hd,hv,x,hx,hh⟩ := h
  unfold RatePack.ok at hw
  let b := Budget.fromPair r
  let ι := p.initial b
  have ha : p.A.real.atom b ι (counts x) = (t.1:ℝ) := (p.event x).value hh ι
  have h1 := hw.apply p.hq hN hd ι (cellOf x)
  have h2 := hw.endpoint p.hq p.hx (counts_valid x).simplex hx
  have ht : (t.1:ℝ) ≤ 1 := ha.symm.trans_le ((Arm.atom_balanced p.good.1 ι).le_one (cellOf x))
  have h3 := hv.sound ht b
  rw [← ha,Arm.negLog] at h3
  change gridError p.A.real p.q b ι (counts x) ≤ ((p.η/4:ℚ):ℝ) at h1
  unfold gridError at h1
  change |((v/b.N:ℚ):ℝ) - _| ≤ (p.η:ℝ)
  have hp : 0 < (p.η:ℝ) := Rat.cast_pos.mpr p.pos
  rw [abs_le] at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  constructor <;> linarith

theorem program : ∃ c : Program, ∀ p : RateArg,
    ∃ v : ℚ, Prints c p.name (nameQ v) ∧ |(v:ℝ) - p.A.real.rate p.q (realVec p.x)| ≤ p.η := by
  obtain ⟨c,h⟩ := terminating (u := name) test (fun _ s => nameQ (value s)) tested out complete
  refine ⟨c,fun p => ?_⟩
  obtain ⟨s,hs,hp⟩ := h p
  exact ⟨_,hp,sound p s hs⟩

end RateArg
end Competing.Alg
