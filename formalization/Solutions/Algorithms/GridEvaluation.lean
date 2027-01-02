module
public import Solutions.Algorithms.Hit

/-! Choose arbitrarily fine integer quotas strictly inside their budgets.
Both grid endpoints can be named by legal labelled populations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace Competing
variable {d : ℕ}

def Budget.fromPair (s : ℕ × ℕ) : Budget :=
  ⟨s.1+1+s.2+1,s.1+1,by omega,by omega⟩

theorem Budget.has_pair (b : Budget) : ∃ s, Budget.fromPair s = b := by
  obtain ⟨N,K,h,h'⟩ := b
  exact ⟨(K-1,N-K-1),by simp [fromPair]; omega⟩

theorem Budget.close {q δ : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < δ) (L d : ℕ) :
    ∃ b : Budget, L ≤ b.N ∧ |b.alpha-q| < δ ∧ 2*(d/(b.N:ℝ)) ≤ δ := by
  obtain ⟨n,hl,hp,ha,he⟩ := ((eventually_ge_atTop L).and
    ((eventually_gt_atTop 0).and ((nat_large hq.1 1).and (nat_large hd (2*d+1))))).exists
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  let k := ⌊q*n⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr ha
  have hm : (k:ℝ) ≤ q*n := Nat.floor_le (mul_nonneg hq.1.le hn.le)
  have ht : k < n := by exact_mod_cast hm.trans_lt (mul_lt_of_lt_one_left hn hq.2)
  refine ⟨⟨n,k,hk,ht⟩,hl,?_,?_⟩
  · change |(k:ℝ)/n-q| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn).mpr hm)),neg_sub,sub_div' hn.ne',
      div_lt_iff₀ hn]
    have hb : q*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · change 2*(d/(n:ℝ)) ≤ δ
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith

theorem simplex.roundPop {v : V d} (hv : simplex v) (b : Budget) :
    ∃ x : Pop d b, tv v (proportions b (counts x)) ≤ d/(b.N:ℝ) := by
  obtain ⟨m,hm,he⟩ := hv.grid b
  obtain ⟨x,rfl⟩ := hm.lift
  exact ⟨x,by rwa [tv_symm]⟩

namespace Alg
def logCheck (p : ℚ) (ε : ℝ) (m : ℕ) (v : ℚ) :=
  0 < p ∧ 0 < m ∧ 1/(m*(p:ℝ)) ≤ ε ∧ negApprox p m = v

theorem logCheck.complete {p : ℚ} {ε : ℝ} (hp : 0 < (p:ℝ)) (he : 0 < ε) :
    ∃ m v, logCheck p ε m v := by
  obtain ⟨m,hm,h⟩ := neg_size hp he
  obtain ⟨v,hv⟩ := QRational.negApprox p m
  exact ⟨m,v,Rat.cast_pos.mp hp,hm,h,hv⟩

theorem logCheck.sound {p v : ℚ} {ε : ℝ} {m : ℕ} (h : logCheck p ε m v) (hl : (p:ℝ) ≤ 1)
    (b : Budget) : |((v/b.N:ℚ):ℝ) - Arm.negLog b p| ≤ ε := by
  obtain ⟨hp,hm,hb,hv⟩ := h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hn : 0 ≤ ε := (by positivity : 0 ≤ 1/(m*(p:ℝ))).trans hb
  obtain ⟨hh,hu⟩ := negApprox_bounds hp' hl hm
  rw [Arm.negLog,Rat.cast_div,Rat.cast_natCast,← sub_div,abs_div,abs_of_pos b.N_real,
    div_le_iff₀ b.N_real]
  apply abs_le.mpr
  have hε : ε ≤ ε*b.N := le_mul_of_one_le_right hn b.one_le
  constructor <;> linarith

namespace PR
variable {X U : Type} [Primcodable U] {u : X → U}
  {d : X → ℕ} {B : X → Budget} {x : ∀ i, Pop (d i) (B i)}

theorem alpha (hn : PR u (fun i => (B i).N)) (hk : PR u (fun i => (B i).K)) :
    QR u (fun i => (B i).alpha) := hk.nr.div hn.nr

theorem fromPair {s : X → ℕ × ℕ} (hs : PR u s) :
    PR u (fun i => (Budget.fromPair (s i)).N) ∧ PR u (fun i => (Budget.fromPair (s i)).K) :=
  ⟨((hs.fst.nadd (const 1)).nadd hs.snd).nadd (const 1),hs.fst.nadd (const 1)⟩

theorem proportions (hd : PR u d) (hn : PR u (fun i => (B i).N))
    (hx : PR u (fun i => popName (x i))) :
    VR u (fun i => Competing.proportions (B i) (counts (x i))) := by
  refine ⟨hd,?_⟩
  intro Y V _ v s j hs hj
  have h := hn.sub s hs
  exact ((h.count (hx.sub s hs) hj).nr.div h.nr)

theorem logCheck {p v : X → ℚ} {m : X → ℕ} {ε : X → ℝ}
    (hp : PR u p) (he : QR u ε) (hm : PR u m) (hv : PR u v) :
    Test u (fun i => Alg.logCheck (p i) (ε i) (m i) (v i)) :=
  ((const 0).lt hp).and (((const 0).nlt hm).and
    (((QR.one.div (hm.nr.mul hp.qr)).le he).and ((hp.qr.negApprox hm).eq hv.qr)))

end PR
end Alg
end Competing
