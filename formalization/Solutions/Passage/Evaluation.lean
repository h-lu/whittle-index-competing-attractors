module
public import Solutions.Passage.Queries
public import Solutions.PositivePassage

/-! Evaluation in the standalone Positive import context. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset
open scoped Classical
namespace Competing

theorem Arm.byTime_eq_hitRec {d : ℕ} : @Arm.byTime d = @Arm.hitRec d := by
  delta Arm.byTime Arm.hitRec
  rfl

namespace Alg.PassPack
variable {d : ℕ} {D : Arm d} {R : Domain d} {w : PassPack}
namespace check

theorem bound {e : ℚ} (h : w.check D R e) (hD : D.Stochastic) (hP : D.positive) (hR : R.valid D) :
    passageBound D R.set e w.n w.N w.γ w.δ := by
  unfold passageBound
  rw [Arm.byTime_eq_hitRec]
  refine ⟨h.γpos,Rat.cast_pos.mp h.2.2.2.2.1.2.1,fun q hq b hb => ?_⟩
  have hc := h.compress hD hP hR hq
  have ha := h.accurate hP hb
  exact ⟨fun hq' _ _ hx hy => hc.sandwich hD hP ha hq'
      (Rat.cast_pos.mpr h.γpos) (by simp [γ]) (h.large hb) hx hy,
    fun _ ho _ hz _ hy ht _ hx => hc.anchor hD hP ha ho hz hy ht hx⟩

end check
end Alg.PassPack

theorem Arm.byTime_le {d : ℕ} {D : Arm d} (hD : D.Stochastic) {b : Budget}
    {x y : Counts d} (hx : ValidCounts b x) (hy : ValidCounts b y) (n : ℕ) :
    D.byTime b y n x ≤ 1 := by
  rw [Arm.byTime_eq_hitRec]
  let X : Cell d b := ⟨x,mem_countSet.mpr hx⟩
  let Y : Cell d b := ⟨y,mem_countSet.mpr hy⟩
  exact (byTime_hit hD X Y n).trans_le (FinChain.hit_le ..)

namespace Alg
namespace PassArg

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
    rw [hl.sound x, ← Arm.byTime_eq_hitRec]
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
  have h3 := hv.sound (by rw [hl.sound, ← Arm.byTime_eq_hitRec]; exact Arm.byTime_le p.good.1 hx hy _) b
  rw [hl.sound, ← Arm.byTime_eq_hitRec] at h3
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
