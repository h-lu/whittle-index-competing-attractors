module
public import Solutions.Balance.Loss
public import Solutions.Balance.Squeeze
public import Solutions.Play.Limits

/-! The transfer formula and the two logarithmic bounds concern the true hard optimum minus Whittle. They hold for the same selected plant, with no regularity restriction for the latter bounds. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}
open Filter Topology Real
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget} {h : P.Pilot η r}
  {ρ ε K : ℝ}
local notation "ℓ" => period P.n
local notation "conv" => budgets P.model.J.closed
local notation "L₀" => (ℓ:ℝ)
local notation "p₀" => P.model.selectProb (P.reading b)
local notation "δ₀" => ε/2/L₀
local notation "K₀" => P.model.K
local notation "f₀" => Timing.fee K b.N


theorem Guarantee.precise (hg : Guarantee h b ρ ε)
    (hs : Selected h.toExperiment b P.toll ρ (δ₀)) (ι : Initial P.d b) :
    |P.model.D.gap b ι - P.model.predicted b| ≤ (K₀+3)*ε := by
  have hv : 0 ≤ p₀ := MeasureTheory.measureReal_nonneg
  have h1 := hg false p₀ hv (fun J hj => (hs J hj).1) ι
  have h2 := hg true p₀ hv (fun J hj => (hs J hj).2) ι
  change |P.model.D.gap b ι - Balance.estimate P.model p₀| ≤ _
  simp only [Balance.sign,ite_true,ite_false,Bool.false_eq_true,neg_one_mul,one_mul] at h1 h2
  exact abs_le.mpr ⟨neg_le.mp h1,h2⟩

theorem Pilot.formula (h : P.Pilot η r) (hc : Prepared P.model) : transferFormula P.model := by
  obtain ⟨a,ρ,hr,hw⟩ := h.watch
  intro U hU hs ε he
  have hn := P.model.K_pos
  let v := ε/(P.model.K+3)
  have hv : 0 < v := by unfold v;positivity
  have hl := length_pos P.n
  have he' : 0 < v/2/(period P.n:ℝ) := by positivity
  have ho : U ⊆ P.model.J.closed := fun _ hu => (hs hu).1
  rw [uniformLarge_iff]
  filter_upwards [(h.guarantee hc hr hw one_pos hv).filter_mono (budgets.mono ho),
    h.toExperiment.selection hU hs hr he' P.toll] with b hg hp ι
  have hh := hg v (mul_le_of_le_one_right hv.le (Balance.fee_le zero_le_one _))
  refine (hh.precise hp ι).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

theorem Guarantee.bound (hk : 0 < K) (he : 0 ≤ ε) (hg : Guarantee h b ρ ε)
    (hb : ∀ J : Post P b, J.Valid h.toExperiment P.toll →
      ∀ d, f₀ ≤ J.μ.pr (J.reaches ρ d)) (ι : Initial P.d b) :
    Balance.sign false*(P.model.D.gap b ι - Balance.estimate P.model f₀) ≤ (K₀+3)*ε ∧
    Balance.sign true*(P.model.D.gap b ι - Balance.estimate P.model (1-f₀)) ≤ (K₀+3)*ε := by
  have hp := Timing.fee_pos K b.N
  have hu := Balance.fee_le hk.le b.N
  have hd : 0 ≤ δ₀ := by positivity
  refine ⟨hg false (f₀) hp.le ?_ ι,hg true (1-f₀) (sub_nonneg.mpr hu) ?_ ι⟩
  · exact fun J hj => (sub_le_self _ hd).trans (hb J hj true)
  intro J hj
  change 1-(1-f₀) - (δ₀) ≤ J.μ.pr (J.reaches ρ false)
  rw [sub_sub_cancel];exact (sub_le_self _ hd).trans (hb J hj false)

theorem Pilot.logarithms (h : P.Pilot η r) (hc : Prepared P.model) :
    logBounds P.model P.model.J.closed := by
  obtain ⟨a,ρ,hr,hw⟩ := h.watch
  obtain ⟨K,hk,hb⟩ := h.toExperiment.both hr P.toll
  obtain ⟨u,hu,hf⟩ := Balance.log_margin P.model hk
  refine ⟨u,hu,uniformLarge_iff.mpr ?_⟩
  have he := Balance.tiny_pos P.model
  filter_upwards [h.guarantee hc hr hw hk he,hb,(budgets.grow _).eventually hf]
    with b hg hs hl ι
  have hp := Timing.fee_pos K b.N
  obtain ⟨h1,h2⟩ := (hg _ le_rfl).bound hk (mul_pos he hp).le hs ι
  have h3 := Balance.squeeze P.model hp.le (Balance.fee_le hk.le _) h1 h2
  exact ⟨hl.trans h3.1,h3.2.trans (sub_le_sub_left hl _)⟩

theorem Pilot.transfer (h : P.Pilot η r) (hc : Prepared P.model) :
    Candidate.transfer P.model := hc.transfer_of (h.formula hc) (h.logarithms hc)

end Plant
end Calendar
end Competing
