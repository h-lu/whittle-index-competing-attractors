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

theorem Arm.byTime_le {d : ℕ} {D : Arm d} (hD : D.Stochastic) {b : Budget}
    {x y : Counts d} (hx : ValidCounts b x) (hy : ValidCounts b y) (n : ℕ) :
    D.byTime b y n x ≤ 1 := by
  let X : Cell d b := ⟨x,mem_countSet.mpr hx⟩
  let Y : Cell d b := ⟨y,mem_countSet.mpr hy⟩
  exact (byTime_hit hD X Y n).trans_le (FinChain.hit_le ..)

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

theorem complete (p : PassArg) : ∃ s, test p s := by
  let ε := p.η/4
  have he : 0 < (ε:ℝ) := Rat.cast_pos.mpr (div_pos p.pos (by norm_num))
  obtain ⟨w,hw⟩ := PassPack.complete p.valid p.good.1 he
  have hb := hw.bound p.good.1 p.good.pos p.valid
  obtain ⟨b,hN,hq,hd⟩ := Budget.close (p.valid.inside p.hq) (Rat.cast_pos.mpr hb.2.1) w.N p.d
  obtain ⟨r,rfl⟩ := b.has_pair
  obtain ⟨x,hx⟩ := p.hx.roundPop (Budget.fromPair r)
  obtain ⟨y,hy⟩ := p.hy.roundPop (Budget.fromPair r)
  obtain ⟨l,hl⟩ := hitCheck.complete p.A y w.n
  have hp : 0 < (hitVal l w.n x:ℝ) := by
    rw [hl.sound x]
    exact (exp_pos _).trans_le ((hb.2.2 _ p.hq _ hN).1 hq _ _ (counts_valid x) (counts_valid y)).1
  obtain ⟨m,v,hv⟩ := logCheck.complete hp he
  exact ⟨(w,r,l,m,v),hw,hN,hq,x,y,by linarith,hl,hv⟩

theorem sound (p : PassArg) (s : Ticket) (h : test p s) :
    |(value s:ℝ) - p.A.real.passage p.q (realVec p.x) (realVec p.y)| ≤ p.η := by
  obtain ⟨w,r,l,m,v⟩ := s
  let b := Budget.fromPair r
  obtain ⟨hw,hN,hq,x,y,hd,hl,hv⟩ := h
  have hx := counts_valid x
  have hy := counts_valid y
  have hb := hw.bound p.good.1 p.good.pos p.valid
  obtain ⟨hu,hm,hh⟩ := (hb.2.2 _ p.hq b hN).1 hq _ _ hx hy
  have h1 := Arm.negLog_abs hu (hm.trans hh)
  have h2 := hw.modulus p.good.1 p.good.pos p.valid p.hq p.hq p.hx p.hy hx.simplex hy.simplex
    (by simpa only [changeSize,sub_self,abs_zero,zero_add] using hd)
  have h3 := hv.sound (by rw [hl.sound]; exact Arm.byTime_le p.good.1 hx hy _) b
  rw [hl.sound] at h3
  change |((v/b.N:ℚ):ℝ) - _| ≤ (p.η:ℝ)
  have h0 : 0 < (p.η:ℝ) := Rat.cast_pos.mpr p.pos
  rw [abs_le] at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  constructor <;> linarith

theorem program : ∃ c : Program, ∀ p : PassArg,
    ∃ v : ℚ, Prints c p.name (nameQ v) ∧
     |(v:ℝ) - p.A.real.passage p.q (realVec p.x) (realVec p.y)| ≤ p.η := by
  obtain ⟨c,h⟩ := terminating (u := name) test (fun _ s => nameQ (value s)) tested out complete
  refine ⟨c,fun p => ?_⟩
  obtain ⟨s,hs,hp⟩ := h p
  exact ⟨_,hp,sound p s hs⟩

end PassArg
end Alg
end Competing
