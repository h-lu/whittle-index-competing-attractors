module
public import Competing.Control

/-! Unproved identifications for the construction in §§5–8, C.2 and G.1.
These conditions are joint conclusions about the finite witness. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

variable {d : ℕ}
def ranked (r : State d → ℕ) (q : ℝ) (x : V d) (i : State d) : ℝ :=
  min (x i) (max (q - ∑ k ∈ Finset.univ.filter (fun k => r k < r i), x k) 0)

def Arm.rankedMean (D : Arm d) (r : State d → ℕ) (q : ℝ) (x : V d) : V d :=
  ∑ i, ((x i - ranked r q x i) • D.row i false + ranked r q x i • D.row i true)

namespace Candidate

/-- The zero-charge normalization, adjacent pairs, and the cheapest active
slack below the neutral state, after the common scaling in (C.11). -/
def prices (C : Construction d) : Prop :=
  C.adjacent ∧ C.D.index C.D₀ = 0 ∧ C.D.Bellman 0 (C.D.gh 0) ∧
  (C.D.gh 0).1 = C.Vstar ∧ C.a < 1 ∧
  0 < C.cheapest ∧ (∀ j, C.D₀ < j → C.cheapest ≤ C.D.slack 0 j true) ∧
  ∀ q ∈ C.J.closed, q < C.a ∧ splitAt q C.π C.D₀ ∧
    C.D.supporting q 0 ∧ C.D.orbitLoss q (C.H q) = C.cycleCost

/-- The fixed closed ball A₀ and the disjoint balls at H use a common radius.
The same finite time works for all phases and quotas. -/
def regions (C : Construction d) : Prop :=
  0 < C.radius ∧ 0 < C.land ∧ simplex C.π ∧
  (∀ q ∈ C.J.closed,
    C.D.period q (C.phase q) C.L ∧ C.H q ≠ {C.π} ∧ C.D.attracting q (C.H q) ∧
    (∀ y ∈ C.H q, Disjoint C.A₀ (ball y C.radius)) ∧
    (∀ y ∈ C.H q, ∀ y' ∈ C.H q, y ≠ y' → Disjoint (ball y C.radius) (ball y' C.radius)) ∧
    (∀ x ∈ C.A₀, C.D.fluid q x ∈ C.A₀ ∧ splitAt q x C.D₀ ∧
      (C.D.fluid q)^[C.land*C.L] x = C.π ∧
      ∀ i a, 0 < z q x i a → C.D.slack 0 i a = 0) ∧
    (∀ y ∈ C.H q, ∀ x ∈ ball y C.radius, (C.D.fluid q)^[C.land*C.L] x = y)) ∧
  ∀ b b' : Budget, b.N = b'.N → b.alpha ∈ C.J.closed → b'.alpha ∈ C.J.closed →
    ∀ m, ValidCounts b m → proportions b m ∈ C.A₀ →
      ∀ y, C.D.countStep m (wCounts b m) y = C.D.countStep m (wCounts b' m) y

/-- Lemma 7.3. After the first update use W for j⋆-1 dates. The final state is
included in the avoidance condition. -/
def pulse (C : Construction d) : Prop :=
  simplex (realVec C.center) ∧ 0 < C.triggerRadius ∧
  ∃ (jstar : ℕ) (η : ℝ), 0 < jstar ∧ 0 < η ∧ ∀ q ∈ C.J.closed,
    C.trigger ⊆ C.A₁ q ∧
    (∃ y ∈ C.H q, tv y (realVec C.center) + η ≤ C.triggerRadius) ∧
    ∀ x ∈ C.trigger,
      let first := C.D.rankedMean C.pulseRank q x
      (∃ i, η ≤ |ranked C.pulseRank q x i - Arm.allocation q x i|) ∧
      tv ((C.D.fluid q)^[jstar-1] first) C.π + η ≤ C.radius ∧
      ∀ k < jstar, (C.triggerRadius : ℝ) + η ≤ tv ((C.D.fluid q)^[k] first) (realVec C.center)

/-- Section 7 and the definition of a date of intervention, on the actual grid. -/
def triggerDates (C : Construction d) : Prop :=
  ∀ b : Budget, b.alpha ∈ C.J.closed →
    (∀ (x : Pop d b) (a : Move b), a ∈ (C.triggered [] x).support →
      (intervention x a ↔ C.onTrigger x)) ∧
    ∀ ι : Initial d b,
      Tendsto (C.D.cesaro C.triggered ι) atTop (𝓝 (C.VB b ι)) ∧
      Tendsto (C.D.frequencyAverage C.triggered ι) atTop (𝓝 (C.dB b ι)) ∧
      ∀ ι', C.VB b ι = C.VB b ι' ∧ C.dB b ι = C.dB b ι'

end Candidate
end Competing
