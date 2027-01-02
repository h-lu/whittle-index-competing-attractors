module
public import Solutions.Fixed.Runs
public import Solutions.Attempt.Slice

/-! One deterministic observation interval for both basins of the same finite arm, uniform in the implemented quota. -/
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
open Scale Filter Colony Attempt Attempt.Short Island
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget} {a T : ℕ}
local notation "A" => P.B.table.make P.ε P.θ
local notation "W" => raw P.n P.δ P.ε b.N
local notation "G" => Scale.guard P.δ P.ε b.N
local notation "ℓ" => period P.n
namespace Pilot
variable (h : P.Pilot η r)
local notation "μ" => reel h.scene.legal b.N T

def duration (b : Budget) :=
  Short.horizon P.n P.δ P.ε b.N (h.toExperiment.rN b)
def endTime (a : ℕ) (b : Budget) := a + h.duration b + raw P.n P.δ P.ε b.N

local notation "H" => h.duration b
local notation "x₀" => Short.unit b.N

theorem slices (a : ℕ) (ha : warm P.n ≤ a) : ∀ᶠ b in budgets P.model.J.closed,
    Slice h.scene b.N b.K a (h.endTime a b) := by
  obtain ⟨c,hc,hv⟩ := h.toExperiment.reverse
  have hs : ∀ᶠ N in atTop, E (-c) N ≤ Short.unit N := floorUnit (neg_lt_zero.mpr hc)
  filter_upwards [budgets.quota _,(budgets.grow _).eventually (Short.sound h.scene),
    h.toExperiment.prob,hv,(budgets.grow _).eventually hs,
    (budgets.grow _).eventually (Short.length h.scene a)]
    with b hb hf hp hr he hl
  exact ⟨h.toExperiment.fit hb,hf,b.lt.le,ha,hp,
    hr.trans (mul_le_mul_of_nonneg_left he ((Scale.pos ..).trans_le hp.1).le),le_rfl,hl _ hp.1⟩

theorem comparison : ∀ᶠ b in budgets P.model.J.closed,
    Short.unit b.N * h.toExperiment.time b ≤ h.duration b ∧
    (h.duration b:ℝ) ≤ (Short.unit b.N + 3*(Short.unit b.N)^2)*h.toExperiment.time b :=
  (h.slices _ le_rfl).mono fun _ q => q.clock

theorem long : ∀ᶠ b in budgets P.model.J.closed,
    E (rare P.δ P.ε/2) b.N ≤ h.duration b := by
  have hp : 0 < rare P.δ P.ε := h.scene.rates.pos.trans h.scene.rates.sparse
  have hu := floorUnit.mul (Lower.exp (rare P.δ P.ε))
    (show rare P.δ P.ε/2 < _ by linarith)
  filter_upwards [h.comparison,h.toExperiment.clocks,(budgets.grow _).eventually hu]
    with b hh hc ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hc.1
    (unit_pos (b.pos.trans b.lt)).le).trans hh.1)

structure Clear (a T : ℕ) (b : Budget) (z : Film (2*P.n) (memory P.n) b.N) : Prop where
  run : Empirical.Run P.B P.ε P.θ P.κ η b T z
  resets : Attempt.resets (P.B.table.make P.ε P.θ) a T (Scale.guard P.δ P.ε b.N) b.K z
  edges : sheltered (P.B.table.make P.ε P.θ) a (h.duration b) (raw P.n P.δ P.ε b.N) b.K P.δ z
  holds : ∀ d, d < period P.n →
    ¬Noise.alarm (P.B.table.make P.ε P.θ) (Colony.residue P.n d) a (a+h.duration b) true b.K z

theorem few_bad (q : Slice h.scene b.N b.K a T) (hb : b.alpha ∈ P.model.J.closed) :
    (μ).pr (fun z => ¬h.Clear a T b z) ≤ (3+14*(ℓ:ℝ))*x₀^2 := by
  rw [show (3+14*(ℓ:ℝ))*x₀^2 = x₀^2 + (2+14*(ℓ:ℝ))*x₀^2 by ring]
  refine le_trans (Chance.cover _ ?_) (add_le_add
    ((Empirical.failure h.scene q.large.sizes q.end_time).trans q.large.basic) q.spill)
  intro z hz
  exact or_iff_not_imp_left.mpr fun hr he => hz ⟨h.run hb (not_not.mp hr),he.1.2,he.2.1,he.2.2⟩

end Pilot
end Plant

end Calendar
end Competing
