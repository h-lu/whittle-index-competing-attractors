module
public import Solutions.Algorithms.GridEvaluation

/-! Approximation on named inputs by the probability of a finite-time hit.
The tolerances, grid, table and log sum are all certified by finite tests. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing

theorem Arm.negLog_abs {b : Budget} {p a ε : ℝ} (hl : exp (-(b.N:ℝ)*(a+ε)) ≤ p)
    (hu : p ≤ exp (-(b.N:ℝ)*(a-ε))) : |negLog b p - a| ≤ ε := by
  have hp := (exp_pos _).trans_le hl
  have h := log_le_log (exp_pos _) hl
  have g := log_le_log hp hu
  rw [log_exp] at h g
  rw [negLog,abs_sub_le_iff,sub_le_iff_le_add,div_le_iff₀ b.N_real,
    sub_le_comm,le_div_iff₀ b.N_real]
  constructor <;> linarith

namespace Alg
structure PassArg extends Query where
  q : ℚ
  x : QVec d
  y : QVec d
  hq : (q:ℝ) ∈ R.set
  hx : simplex (realVec x)
  hy : simplex (realVec y)

namespace PassArg

def name (p : PassArg) :=
  (p.input,nameQ p.q,vecCode p.x,vecCode p.y,nameQ p.η)

abbrev Ticket := PassPack × (ℕ × ℕ) × List ℚ × ℕ × ℚ
abbrev trial := pairInput (W := Ticket) name

def test (p : PassArg) (s : Ticket) : Prop :=
  let (w,r,l,m,v) := s
  let b := Budget.fromPair r
  let ε := p.η/4
  w.check p.A.real p.R ε ∧ w.N ≤ b.N ∧ |b.alpha-p.q| < w.δ ∧
  ∃ x y : Pop p.d b, tv (realVec p.x) (proportions b (counts x)) +
      tv (realVec p.y) (proportions b (counts y)) ≤ w.δ ∧
    hitCheck p.A y w.n l ∧ logCheck (hitVal l w.n x) ε m v

def value (s : Ticket) : ℚ := s.2.2.2.2 / (Budget.fromPair s.2.1).N

theorem tested : Test trial (fun t => test t.1 t.2) := by
  have h := PR.input trial
  have hi : PR trial (fun t => rateInput t.1.A t.1.R) := h.fst.fst
  have ha := hi.ratePair.fst
  have hd := ha.dim
  have hq : PR trial (fun t => t.1.q) := h.fst.snd.fst.unname
  have hx : VR trial (fun t => realVec t.1.x) := hd.vr h.fst.snd.snd.fst
  have hy : VR trial (fun t => realVec t.1.y) := hd.vr h.fst.snd.snd.snd.fst
  have he : PR trial (fun t => t.1.η) := h.fst.snd.snd.snd.snd.unname
  have he' := (he.div (PR.const 4)).qr
  have hw := h.snd.fst
  have hr := h.snd.snd.fst.fromPair
  have hl := h.snd.snd.snd.fst
  have hm := h.snd.snd.snd.snd.fst
  have hv := h.snd.snd.snd.snd.snd
  have hp := hw.passData.snd.snd.snd
  have hδ := hp.snd.snd.qr
  unfold test
  refine (ha.passCheck hi.ratePair.snd he' hw).and ((hp.snd.fst.nle hr.1).and
    ((((hr.1.alpha hr.2).minus hq.qr).abs.lt hδ).and ?_))
  apply (hd.enumPop hr.1).ex
  intro Y U _ u s x hs hX
  apply ((hd.enumPop hr.1).sub s hs).ex
  intro Z V _ v t y ht hY
  let f := s ∘ t
  have hg := hs.sub t ht
  have hd' := hd.sub f hg
  have hn := hr.1.sub f hg
  have hk := hr.2.sub f hg
  have hT := hp.fst.sub f hg
  have hL := hl.sub f hg
  have hP := hX.sub t ht
  have h1 := (hx.sub f hg).tv (hd'.proportions hn hP)
  have h2 := (hy.sub f hg).tv (hd'.proportions hn hY)
  exact ((h1.add h2).le (hδ.sub f hg)).and
    (((ha.sub f hg).hitCheck hn hk hY hT hL).and
      ((hL.hitVal hT hP).logCheck (he'.sub f hg) (hm.sub f hg) (hv.sub f hg)))

theorem out : PR trial (fun t => nameQ (value t.2)) := by
  have h := (PR.input trial).snd.snd
  exact (h.snd.snd.snd.div h.fst.fromPair.1.rat).qname

end PassArg
end Alg

open Filter Topology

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

end Competing
