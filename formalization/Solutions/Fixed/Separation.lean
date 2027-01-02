module
public import Solutions.Fixed.Experiment

/-! Upper, lower and reverse estimates uniformly on the full closed band for the same constructed arm. -/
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
open Scale Island Filter
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget}
namespace Experiment
variable (h : P.Experiment η r)
include h

theorem fit (hb : b.alpha ∈ P.model.J.closed) :
    Fit P.B P.ε P.θ b.N b.K η :=
  h.scene.fit (b.pos.trans b.lt) (h.ready.built.quota (h.ready.control.range b.alpha hb))

theorem left : 1/2 < (P.model.J.left:ℝ) := by
  rw [P.segment]
  have hp : 0 < (distance P.w P.ε P.h:ℝ) :=
    Rat.cast_pos.mpr (distance_pos h.ready.tuned.width h.ready.built.slow.pos P.h)
  unfold band;push_cast;linarith

def rN (b : Budget) := h.scene.prob b.N b.K
def time (b : Budget) := raw P.n P.δ P.ε b.N / h.rN b

theorem prob : ∀ᶠ b in budgets P.model.J.closed,
    E (-(waitRate P.κ P.ε)) b.N ≤ h.rN b ∧ h.rN b ≤ E (-(rare P.δ P.ε)) b.N := by
  filter_upwards [(budgets.grow _).eventually h.scene.bounds,budgets.quota _] with b hh hb
  exact hh _ (h.fit hb).quota

theorem positive : ∀ᶠ b in budgets P.model.J.closed, 0 < h.rN b :=
  h.prob.mono fun _ hh => (Scale.pos ..).trans_le hh.1

theorem reverse :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in budgets P.model.J.closed,
      h.scene.prob b.N (b.N-b.K) ≤ h.rN b * E (-c) b.N := by
  let x := (P.model.J.left:ℝ)-1/2
  have hx : 0 < x := sub_pos.mpr h.left
  have hl : (P.model.J.left:ℝ) < 1 := by
    have hi : P.model.J.nontrivial := h.ready.control.interval
    exact_mod_cast hi.2.1.trans hi.2.2
  have hu : x ≤ 1 := by unfold x;linarith
  have hr : 0 < rare P.δ P.ε := h.scene.rates.pos.trans h.scene.rates.sparse
  refine ⟨x*rare P.δ P.ε/3,by positivity,?_⟩
  filter_upwards [(budgets.grow _).eventually (h.scene.reverse x hx hu),budgets.quota _] with b hh hb
  exact hh _ b.lt.le (h.fit hb).quota (by
    have hq : (P.model.J.left:ℝ) ≤ b.alpha := hb.1
    unfold x;change _ ≤ b.alpha;linarith)

theorem clocks : ∀ᶠ b in budgets P.model.J.closed,
    E (rare P.δ P.ε) b.N ≤ h.time b ∧ h.time b ≤ E (2*waitRate P.κ P.ε) b.N := by
  have hs : speed P.δ P.ε < waitRate P.κ P.ε := by
    have h₁ : 0 < speed P.δ P.ε := h.scene.rates.pos
    have h₂ : 1000*speed P.δ P.ε < waitRate P.κ P.ε := h.scene.rates.less
    linarith
  filter_upwards [h.prob,(budgets.grow _).eventually (h.scene.raw_upper.bound hs),
    (budgets.grow _).eventually (h.scene.grow.eventually (eventually_ge_atTop 1))]
    with b hh hu hl
  have hp := (Scale.pos ..).trans_le hh.1
  rw [time,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · refine (mul_le_mul_of_nonneg_left hh.2 (Scale.pos ..).le).trans ?_
    rw [Scale.minus,mul_inv_cancel₀ (Scale.pos ..).ne']
    exact_mod_cast hl
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh.1 (Scale.pos ..).le))
  rw [← Scale.plus,show ∀ x : ℝ, 2*x + -x = x by intro x;ring]

end Experiment
end Plant

end Calendar
end Competing
