module
public import Solutions.Play.Schedule

/-! One deterministic observation date works after either commitment, or after a rival launch. Earlier dates track the calibrated intermediate cycle. -/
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

open Filter Topology Real
variable {Ω : Type} {μ : Chance Ω} {T i j k t a n : ℕ} {c u A B D F R Λ ρ α : ℝ}
  {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N} {z : ℕ → Row (2*P.n) (memory P.n) b.N}
  {d : Bool}

local notation "r₀" => S.program.exponent
local notation "k₀" => P.ticks b.N
local notation "n₀" => P.count b.N
local notation "m₀" => P.last b.N
local notation "t₀" => P.date b.N
local notation "t₁" => P.duration b.N
local notation "j₀" => Timing.reveal r₀ k₀
local notation "l₀" => Timing.finish r₀ k₀
local notation "u₀" => P.stop b.N
local notation "β₀" => P.A.β b.alpha
local notation "ξ₀" => P.model.ξ b.alpha
local notation "I₀" => P.load b.alpha
local notation "δ₀" => P.rawError b.N
local notation "η₀" => P.tol b.N
local notation "Y" => P.input b z
local notation "M₁" => P.multiplier
local notation "W" => P.signal b z
local notation "F₁" => P.finalRow b z
local notation "Z" => P.sample b z
local notation "e₀" => Innovation.error Q b z
local notation "V₀" => fun t => Empirical.point b (z t)
local notation "amp" => Timing.amp b.N n₀
local notation "sd" => Timing.σ b.N
local notation "sp" => Timing.spread b.N n₀
local notation "cap" => P.rate*η₀
local notation "stage₀" => (stage b.N:ℝ)+3


theorem nominal_eq (P : Plant S) (q : ℝ) :
    P.nominal q =
      orbit P.U.circuit.layout P.w P.δ P.ε P.θ q
        (P.U.periodRow S.rest (((P.U.circuit.layout.board P.w P.δ).apparatus P.ε P.θ).β q / P.w)) := rfl

namespace Scheduled
variable (h : P.Scheduled b)
include h

theorem arrives (hz : P.racing b z)
    (hf : Signal.amplify h.ready.built * η₀ ≤ ρ)
    (ht : t ≤ u₀+3) (hd : Relay.Decision P.U P.w P.δ β₀ (Y) t₁ a m₀ η₀ t d) :
    P.landed b ρ d z := by
  have hc : Cycle P.C.layout P.w P.δ P.ε P.θ b.alpha (P.C.state Logic.Table.lit P.w β₀) :=
    h.ready.control.toConfig.cycle (q := b.alpha) h.quota
  have he := h.slack
  have hh := (h.ready.path z).arrive hd hc (by omega)
    (fun i hi => (hz.2 i hi).trans h.quiet.bound)
  rw [landed,date,base]
  exact hh.trans hf

theorem rival {s : ℕ} {Z₁ : ℕ → ℝ}
    (hr : Empirical.Rival P.U P.w P.δ (Signal.activity Z₁) Z₁ s)
    (hy : (Y) = Relay.atTime Z₁ s)
    (hc : Relay.Course P.U P.w P.δ β₀ (Y) t₁)
    (hf : Signal.amplify h.ready.built * η₀ ≤ ρ)
    (hz : Small (Q) b t₁ δ₀ z) :
    P.landed b ρ false z := by
  have he := h.slack
  have hu : t₀+ℓ ≤ t₁ := by rw [date,duration,Nat.succ_mul]
  simp only [landed,base,Relay.goal,Bool.false_eq_true,ite_false]
  refine le_trans ((h.ready.path z).challenge hc hr hy ?_ hu
    (η := η₀) fun i _ hi => (hz i (by omega)).trans h.quiet.bound) hf
  rw [span,← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (by unfold Relay.Course.clearing;omega)

theorem follows (hz : P.racing b z) (hs : Relay.Relaxed P.U S.rest P.δ a ρ)
    (he : δ₀ ≤ 8*ρ) (hl : (a+3)*ℓ+3*span P.n ≤ i) (hu : i < n₀*ℓ) :
    ‖(V₀) i - P.nominal b.alpha i‖ ≤ Signal.amplify h.ready.built * (8*ρ) := by
  obtain ⟨u,hf⟩ := h.approach hz hs
  have ht := hu.le.trans h.earlier
  have hh := (h.ready.path z).approach hf (h.ready.intermediate h.quota) hl ht
    (hu.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    (fun _ _ hi => (hz.2 _ (hi.trans ht)).trans he)
  rw [nominal_eq]
  exact hh

end Scheduled

end Plant
end Calendar
end Competing
