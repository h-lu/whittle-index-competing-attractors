module
public import Solutions.Fixed.Gains

/-! Physical parameters and the two intervals for one instance.
No programs, laws of performance or asymptotic results are data. -/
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

structure Plant (S : Spec I) where
  w : ℚ
  κ : ℚ
  δ : ℚ
  bound : ℚ
  ticket : Find.Ticket
  inner : Segment

namespace Plant
variable (P : Plant S)

abbrev U (_ : Plant S) := S.program.table
abbrev C := P.U.circuit
abbrev n := P.C.n
abbrev B := P.C.layout.board P.w P.δ
abbrev ε := P.ticket.1
abbrev θ := Find.table P.n P.ticket.2.1
abbrev h := P.ticket.2.2.2.2
abbrev A := P.B.apparatus P.ε P.θ
abbrev d := size (2*P.n) (memory P.n)
abbrev v := P.C.values Logic.Table.lit P.w P.δ P.ε
abbrev T := {Find.tune P.U S.rest P.w P.δ P.ticket with I := P.inner}

def model : Construction P.d :=
  {Find.result P.U S.rest P.w P.δ P.ticket with I := P.inner}

structure Ready : Prop where
  computer : Accurate S
  tuned : Kick.Tuned P.C.layout P.w P.κ P.δ
  checked : Find.Valid P.U P.w P.δ P.bound 0 P.ticket

theorem chosen (h : Accurate S) {w κ δ b : ℚ}
    (hw : Kick.Tuned S.program.table.circuit.layout w κ δ) (hb : 0 < b) :
    ∃ P : Plant S, P.w = w ∧ P.κ = κ ∧ P.δ = δ ∧ P.ε < b ∧
      P.Ready ∧ Prepared P.model ∧ localStructure P.model := by
  obtain ⟨t,J,ht,hp⟩ := Find.select S.program.gains S.quiet S.decay hw hb
  refine ⟨⟨w,κ,δ,b,t,J⟩,rfl,rfl,rfl,?_,⟨h,hw,ht⟩,hp⟩
  simpa [Find.charge] using ht.1

theorem update {m p} (A : Hardware m p) (x : QVec (size m p)) (T : Tuning m p) (J) :
    {A.pack x T with I := J} = A.pack x {T with I := J} := rfl

theorem identity : P.model = P.C.model Logic.Table.lit P.w P.δ P.ε P.θ P.T :=
  update P.A P.v (Find.tune P.U S.rest P.w P.δ P.ticket) P.inner
theorem real_arm : P.model.arm = P.A.arm P.v := rfl
theorem segment : P.model.J = band P.w P.ε P.h := rfl
theorem period_length : P.model.L = period P.n := rfl
theorem matrix : P.model.covariance = P.U.covariance P.w P.δ P.ε P.θ S.rest := rfl

namespace Ready
variable {P} (h : P.Ready)
include h

theorem built : P.B.Built P.ε P.θ :=
  h.tuned.assemble P.U.valid.layout_valid h.checked.2.1 h.checked.2.2.1

theorem calibrated : P.U.Calibrated P.w P.δ P.ε P.θ := h.checked.2.2.2.1

theorem control : P.C.Control Logic.Table.lit P.w P.δ P.ε P.θ P.T := by
  have hu := Find.control P.U S.rest S.program.gains h.tuned h.checked
  exact ⟨⟨hu.setting,hu.room,hu.built,hu.rad,hu.period_eq,hu.landing,
    hu.interval,hu.range,hu.center,hu.close⟩,hu.steer,hu.small,hu.near⟩

theorem input (q : ℝ) : P.model.ξ q = 2^P.h * (P.A.β q / P.w) :=
  band_scale P.segment h.tuned.width h.built.slow.pos q

theorem offset : P.w/2^P.h < P.δ/20 := h.checked.2.2.2.2.2.2.2.1

theorem zone :
    Capacity.Zone P.model h.built.legal.Q (memory P.n+2) (fun q => (1+(P.ε:ℝ))*(P.model.a-q))
      ((P.ε:ℝ)*(P.ε*P.δ/2)^2) := by rw [P.identity];exact h.control.zone

theorem swap : P.model.swapLands := by rw [P.identity];exact h.control.swap h.tuned.toOrder

end Ready
end Plant
end Calendar
end Competing
