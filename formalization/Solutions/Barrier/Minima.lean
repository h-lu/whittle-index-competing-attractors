module
public import Solutions.Spectrum.Consequences
public import Solutions.Corollary3_8

/-! Zero-action entrances and identification of both minimizers.
The real-quota argument uses only the uniform gap bounds on the larger
interval, so also applies at irrational inputs and the two endpoints. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset Topology
open scoped Classical
namespace Competing
variable {d : ℕ} {D : Arm d} {q : ℝ} {C : Construction d}

theorem Arm.minimizing.eq_of_free {E F : Orbit d} (he : D.minimizing q E)
    (hf : D.finiteChain q) (hD : D.Stochastic) (hP : D.positive)
    (hF : D.orbit q F) (hz : D.between q E F = 0) : E = F := by
  have hr := he.reverse hf hD hP hF hz
  obtain ⟨x,hx⟩ := he.1.nonempty
  have hsub : F ⊆ E := by
    intro y hy
    exact he.1.same hf hD hP hx (hF.simplex hD hy)
      ((he.1.between_eq hF hD hP hx hy).symm.trans hz)
      ((hF.between_eq he.1 hD hP hy hx).symm.trans hr)
  obtain ⟨y,hy⟩ := hF.nonempty
  have h1 := (period_iff.mp (he.1.periodic hD (hsub hy))).2.2
  have h2 := (period_iff.mp (hF.periodic hD hy)).2.2
  exact (eq_of_subset_of_card_le hsub (h1.symm.trans h2).le).symm

/-- The action consequence of the displaced trajectories in the entrance lemma. -/
def Construction.entrances (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, ∀ E, C.D.orbit q E →
    C.D.between q E {C.π} = 0 ∨ C.D.between q E (C.H q) = 0

namespace Candidate

theorem localStructure.domain (h : localStructure C) :
    ∃ R, Domain.valid C.D R ∧ R.set = C.I.closed := by
  obtain ⟨k,L,hL,_⟩ := h.2.2.2
  exact ⟨.band C.I L,⟨h.1.1,h.1.2.1.le,h.1.2.2,hL⟩,rfl⟩

theorem localStructure.dom (h : localStructure C) (hq : q ∈ C.I.closed) :
    inDomain C.D q := by
  obtain ⟨R,hR,he⟩ := h.domain
  exact ⟨R,hR,he.symm ▸ hq⟩

theorem logBounds.along {S : Set ℝ} (h : logBounds C S) {B : Sizes} (hb : along B q)
    (hs : ∀ᶠ n in atTop, (B n).alpha ∈ S) (ι : Starts d) :
    slow B (gapSeq C.D ι B) ∧ slow B (fun n => 1 - gapSeq C.D ι B n) := by
  obtain ⟨a,ha,hh⟩ := h
  have hu := hh.along hb hs
  constructor <;> intro c hc <;>
    filter_upwards [hu,hb.1.eventually (log_floor_exp ha hc)] with n hn he
  · simpa only [gapSeq,Budget.decay,neg_mul,mul_comm c] using he.trans (hn (ι _)).1
  simpa only [gapSeq,Budget.decay,neg_mul,mul_comm c] using he.trans (le_sub_comm.mp (hn (ι _)).2)

theorem transferData.cycle (h : transferData C) : 1 < C.cycleCost :=
  lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_pos.mpr h.2.2.2.1))

theorem transfer.minima (h : transfer C) (hl : localStructure C)
    (hr : regions C) (hc : prices C) (ha : C.entrances) : twoMinima C := by
  intro q hq
  have hqj := C.J.inside_closed (hl.2.1 hq)
  have hu := hl.dom hq
  have hf := hu.finite
  obtain ⟨_,_,hfix,hs,_⟩ := h.2.1.1 q hqj
  have hp := (hfix _).mpr rfl
  obtain ⟨_,hne,hH,_⟩ := hr.2.2.2.1 q hqj
  have hL : 1 < C.D.orbitLoss q (C.H q) :=
    h.1.cycle.trans_eq (hc.2.2.2.2.2.2.2 q hqj).2.2.2.symm
  refine ⟨hf,hfix,hs,hp.orbit,hH,hne,zero_lt_one.trans hL,?_⟩
  have hg := h.1.1
  have possibilities (E) (hE : C.D.minimizing q E) : E = {C.π} ∨ E = C.H q :=
    (ha q hq E hE.1).imp (hE.eq_of_free hf hg.1 hg.pos hp.orbit)
      (hE.eq_of_free hf hg.1 hg.pos hH.1)
  obtain ⟨B,_,hb⟩ := full_schedule hu.inside
  let ι : Starts d := fun _ => PMF.pure (fun _ => C.D₀)
  obtain ⟨hlow,hupper⟩ := h.2.2.2.2.along hb (hb.eventually_closed (hl.2.1 hq)) ι
  have ht : C.D.tied q C.π := by
    rcases Arm.comparison_cases hg.1 hf hp with h1|h2|h3
    · exact (hlow.not_exp ((Solution.proves_corollary3_8 d C.arm hg q hu C.π hp
        hs.exists B hb (fun n => ι (B n))).1.mpr h1)).elim
    · have hm := Solution.proves_corollary3_7.2 d C.arm hg q hu C.π hp B hb (fun n => ι (B n))
      have hlu : liminf (gapSeq C.D ι B) atTop ≤ 1 :=
        liminf_le_of_frequently_le (hupper.positive.mono
          (fun _ hn => (sub_pos.mp hn).le)).frequently
          (isBoundedUnder_of_eventually_ge (hlow.positive.mono fun _ hn => hn.le))
      obtain ⟨E,hE,he⟩ := hm.1.1
      rcases possibilities E hE with heq|heq
      · have hu' := (Arm.beaten.iff hp hf hg.1).mp h2
        exact (hu'.ne (heq ▸ hE.2.symm)).elim
      rw [heq] at he
      exact (hL.not_ge (he.symm.trans_le (hm.2.2.1.trans hlu))).elim
    exact h3
  obtain ⟨hm,E,hE,hE'⟩ := ht
  rw [(possibilities E hE).resolve_left hE'] at hE
  exact fun F => ⟨possibilities F,by rintro (rfl|rfl) <;> assumption⟩

end Candidate
end Competing
