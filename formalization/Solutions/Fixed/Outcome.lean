module
public import Solutions.Fixed.Gaussian
public import Solutions.Gaussian.Average
public import Solutions.Gaussian.Outcome

/-! Specialize both Gaussian alternatives to the same calibrated finite plant, allowing the implemented quota to vary. -/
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
open Innovation Memory.Calibration Colony
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget}
local notation "Q" => P.B.table.make P.ε P.θ
local notation "PopRow" => Row (2*P.n) (memory P.n) b.N
local notation "ℓ" => period P.n


open Filter Topology MeasureTheory
variable {A : ℕ → Trial (2*P.n) (memory P.n)}


theorem Ready.positive (h : P.Ready) : P.model.sigma.PosDef :=
  Logic.Table.definite S.quiet h.tuned.room h.built h.calibrated

theorem Experiment.aligned {R : Trial (2*P.n) (memory P.n)} (h : P.Experiment η r)
    (hb : R.b.alpha ∈ P.model.J.closed)
    (hx : Law h.scene.legal R.b R.μ (R.n*period P.n) R.X)
    (hy : R.Y = P.nominal R.b.alpha) :
    R.Valid h.scene.legal P.screen P.multiplier (ℓ) P.model.sigma := by
  cases R with
  | mk b Ω μ X n Y =>
    change Y = P.nominal b.alpha at hy
    subst Y
    exact h.valid hb hx

structure Reference (h : P.Experiment η r)
    (A : ℕ → Trial (2*P.n) (memory P.n)) : Prop where
  grows : Tendsto (fun k => (A k).n) atTop atTop
  quota : ∀ᶠ k in atTop, (A k).b.alpha ∈ P.model.J.closed
  path : ∀ᶠ k in atTop, Law h.scene.legal (A k).b (A k).μ ((A k).n * period P.n) (A k).X
  site : ∀ᶠ k in atTop, (A k).Y = P.nominal (A k).b.alpha
  approach : Trial.Tracks A (period P.n)

namespace Reference
variable {h : P.Experiment η r}

theorem normal (ha : Reference h A) :
    Tendsto (fun k => (A k).output P.screen (Q) P.multiplier (ℓ)) atTop
      (𝓝 (Trial.gaussian P.model.sigma)) := by
  have ht : ∀ᶠ k in atTop, (A k).Valid h.scene.legal P.screen P.multiplier (ℓ) P.model.sigma := by
    filter_upwards [ha.quota,ha.path,ha.site] with k hb hx hy
    exact h.aligned hb hx hy
  exact Trial.normal h.ready.mult (length_pos _) P.repeat_screen h.ready.positive ha.grows ht
    (ha.approach.average_zero (length_pos _) ha.grows (ht.mono fun _ hh => hh.simplex))

theorem alternatives (ha : Reference h A) {u} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {D E : ∀ i, (A i).Ω → Prop}
    (h₁ : Gauss.Ensures (fun k => (A k).μ)
      (fun k => (A k).score P.screen (Q) P.multiplier (ℓ)) (Gauss.lead u) D)
    (h₀ : Gauss.Ensures (fun k => (A k).μ)
      (fun k => (A k).score P.screen (Q) P.multiplier (ℓ)) (fun x => -Gauss.lead u x) E)
    (hd : ∀ᶠ i in atTop, ∀ z, D i z → ¬E i z) :
    Tendsto (fun i => (A i).μ.pr (D i)) atTop (𝓝 (P.model.selectProb u)) ∧
    Tendsto (fun i => (A i).μ.pr (E i)) atTop (𝓝 (1-P.model.selectProb u)) :=
  Gauss.certain h.ready.positive hu ha.normal h₁ h₀ hd
end Reference
end Plant

end Calendar
end Competing
