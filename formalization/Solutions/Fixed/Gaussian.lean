module
public import Solutions.Fixed.Runs
public import Solutions.Gaussian.Normal

/-! The orbit and matrix used by the Gaussian comparison are the calibrated ones for this plant and implemented quota. -/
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

def middle (P : Plant S) (q : ℝ) :=
  P.U.periodRow S.rest (P.A.β q / P.w)

def nominal (P : Plant S) (q : ℝ) :=
  orbit P.C.layout P.w P.δ P.ε P.θ q (P.middle q)

def screen (P : Plant S) := P.U.projection P.w P.δ
def multiplier (P : Plant S) := ((P.ε:ℝ)*P.w)⁻¹

def trial (P : Plant S) {Ω : Type} (μ : Chance Ω) (b : Budget)
    (X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N) (n : ℕ) :
    Trial (2*P.n) (memory P.n) :=
  ⟨b,Ω,μ,X,n,P.nominal b.alpha⟩

theorem Ready.beta (h : P.Ready) {q : ℝ} (hb : q ∈ P.model.J.closed) :
    P.A.β q ∈ Set.Icc 0 ((P.δ:ℝ)/20) := by
  have hv := h.control.range q hb
  refine ⟨?_,(le_abs_self _).trans (h.built.quota hv)⟩
  exact div_nonneg (sub_nonneg.mpr hv.1) (Rat.cast_pos.mpr h.built.slow.pos).le

theorem Ready.mult (h : P.Ready) : 0 < P.multiplier :=
  inv_pos.mpr (mul_pos (Rat.cast_pos.mpr h.built.slow.pos) (Rat.cast_pos.mpr h.tuned.width))

theorem repeat_screen (P : Plant S) : P.screen.Repeats P.A (period P.n) :=
  seen_cyclic P.U.coeff P.B P.A

theorem Ready.intermediate (h : P.Ready) {q : ℝ} (hb : q ∈ P.model.J.closed) :
    Cycle P.C.layout P.w P.δ P.ε P.θ q (P.middle q) :=
  (Logic.Table.common S.quiet h.tuned.room h.built h.calibrated (h.beta hb)).1

theorem Experiment.valid {Ω : Type} {μ : Chance Ω}
    {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N} {n} (h : P.Experiment η r)
    (hb : b.alpha ∈ P.model.J.closed)
    (hx : Law h.scene.legal b μ (n*period P.n) X) :
    (P.trial μ b X n).Valid h.scene.legal P.screen P.multiplier (ℓ) P.model.sigma := by
  obtain ⟨_,he⟩ := Logic.Table.common S.quiet h.ready.tuned.room h.ready.built
    h.ready.calibrated (h.ready.beta hb)
  have hc' := h.ready.intermediate hb
  refine ⟨hx,?_,?_,?_⟩
  · dsimp only [trial,nominal]
    exact fun t => hc'.simplex t
  · dsimp only [trial,nominal]
    intro j t _
    exact hc'.periodic (show j*period P.n+t ≡ t [MOD period P.n] by simp [Nat.ModEq])
  dsimp only [Trial.matrix,trial,nominal,Construction.sigma,P.matrix]
  ext i j
  change P.multiplier^2 / 3 * rawMatrix P.screen P.C.layout P.w P.δ P.ε P.θ b.alpha
    (P.middle b.alpha) (side i) (side j) = (P.U.covariance P.w P.δ P.ε P.θ S.rest i j:ℝ)
  rw [screen,middle,he,Logic.Table.covariance,multiplier]
  push_cast
  ring

end Plant

end Calendar
end Competing
