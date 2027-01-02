module
public import Solutions.Capacity.Supply
public import Solutions.Barrier.Threshold

/-! Compare the true stationary intervention frequency to the
capacity estimate. The lower bound on the barrier is uniform on the
closed real interval, including both rational endpoints. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real
namespace Competing
open Candidate
variable {d : ℕ} {C : Construction d} {I : Segment} {q c : ℝ}

theorem Segment.nontrivial.schedule (h : I.nontrivial) (hq : q ∈ I.closed) :
    ∃ B, along B q ∧ ∀ᶠ n in atTop, (B n).alpha ∈ I.closed := by
  have hu (x : ℚ) (hx : (x:ℝ) ∈ I.closed) :
      ∃ B, along B x ∧ ∀ᶠ n in atTop, (B n).alpha ∈ I.closed :=
    ⟨multiples x,along_multiples (h.rat hx),.of_forall fun n => by
      rw [(multiples_exact (h.rat hx) n).2];exact hx⟩
  rcases hq.1.eq_or_lt with he|hl
  · rw [← he];exact hu _ (he.symm ▸ hq)
  rcases hq.2.eq_or_lt with he|hr
  · rw [he];exact hu _ (he ▸ hq)
  obtain ⟨B,_,hb⟩ := full_schedule (h.inside01 hq)
  exact ⟨B,hb,hb.eventually_closed ⟨hl,hr⟩⟩

theorem Candidate.exponentLaw.separate (h : exponentLaw C) (hc : ContinuousOn C.B₀ C.I.closed)
    (hp : prices C) (hj : C.J.nontrivial) (hl : localStructure C)
    (hb : ∀ᶠ b in budgets C.J.closed, ∀ ι, C.dB b ι ≤ b.decay (C.capRate b.alpha + c))
    (hq : q ∈ C.I.closed) : C.capRate q + c ≤ C.B₀ q := by
  obtain ⟨B,hu,hi⟩ := hl.1.schedule hq
  let ι : Starts d := fun _ => PMF.pure (fun _ => C.D₀)
  obtain ⟨hv,ht⟩ := h.limit hc hq hu hi ι
  have ha := hu.eventually_closed (hl.2.1 hq)
  have hm := ((hp.cap_continuous hj) q (C.J.inside_closed (hl.2.1 hq))).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu.2 ha)
  apply le_of_tendsto_of_tendsto (hm.add_const c) ht
  filter_upwards [hv,(uniformLarge_iff.mpr hb).along hu ha] with n hn hN
  exact Budget.decrease ((Arm.decay_log hn (B n)).trans_le (hN _))

namespace Capacity.Zone
variable {δ : ℝ} {n : ℕ} {Q : FinChain (State d)} {r : ℝ → ℝ}

theorem capacity (h : Zone C Q n r δ) (hs : C.swapLands) (ht : transfer C)
    (hl : localStructure C) (hp : pulse C) (ha : C.allEntrances) :
    hardCost C ∧ ∃ c : ℝ, 0 < c ∧ ∀ q ∈ C.I.closed, C.capRate q + c ≤ C.B₀ q := by
  obtain ⟨hh,c,hc,hb⟩ := h.sharp hs ht hp ha (hl.2.1.trans C.J.inside_closed)
  have hm := ht.minima hl h.regions h.price (ha.restrict hl)
  have hrec := (ht.recovery_all h.price h.regions hp ha).1
  have he := ht.exponents hm h.regions hl (ha.restrict hl) hrec.2.2.2.2.2.2.2.1
  have hu := (hm.effective h.good h.regions hl).1
  exact ⟨hh,c,hc,fun _ hq => he.separate hu h.price h.nontrivial hl hb hq⟩

end Capacity.Zone
end Competing
