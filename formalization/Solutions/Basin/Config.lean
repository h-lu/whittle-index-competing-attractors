module
public import Solutions.Basin.Radius

/-! The same rational data for the neutral chain, orbit and prices.
The two time scales, word memory and period, remain different. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {w δ ε : ℚ} {θ : Trim C.n} {U : SetUp C.n} {q : ℝ}

structure Config (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n)
    (U : SetUp C.n) : Prop where
  setting : C.Setting on
  room : C.layout.Room w δ
  built : (C.layout.board w δ).Built ε θ
  rad : C.Radius on w δ ε θ U.radius
  period_eq : U.L = period C.n
  landing : U.land = land
  interval : U.J.nontrivial
  range : ∀ q ∈ U.J.closed, inBand δ ε q
  center : realVec U.center = C.centerPt on w δ ε θ
  close : ∀ q ∈ U.J.closed, tv (C.trace on w δ ε θ q (pulse C.n)) (realVec U.center) ≤ U.radius

namespace Config
variable (h : C.Config on w δ ε θ U)
include h

theorem family : (C.layout.board w δ).Family ε θ (C.pool C.tape) (C.multiplier on w δ ε) U :=
  ⟨h.built,h.setting.valid.tape ..,h.setting.factor_pos h.room h.built,h.interval,h.rad.pos,
    h.rad.small,h.range⟩

theorem cycle (hq : q ∈ U.J.closed) :
    Cycle C.layout w δ ε θ q (C.settingAt on w δ ε θ q) :=
  h.setting.cycle h.room h.built (h.range q hq)

theorem center_simplex : simplex (realVec U.center) := by
  rw [h.center]
  exact (h.setting.cycle h.room h.built (Setting.half_band h.room h.built)).simplex (pulse C.n)

theorem lands (hq : q ∈ U.J.closed) (r) (x) (hx : x ∈ ball (C.trace on w δ ε θ q r) U.radius) :
    let A := C.model on w δ ε θ U
    (A.D.fluid q)^[A.land*A.L] x = C.trace on w δ ε θ q r := by
  change (((C.rig w δ ε θ).arm (C.values on w δ ε)).real.fluid q)^[U.land*U.L] x = _
  rw [h.period_eq,h.landing]
  exact h.rad.landings q (h.range q hq) r x hx

theorem phase_eq (hq : q ∈ U.J.closed) :
    (C.model on w δ ε θ U).phase q = C.trace on w δ ε θ q (pulse C.n) :=
  h.lands hq (pulse C.n) (realVec U.center)
    ⟨h.center_simplex,by rw [tv_symm];exact h.close q hq⟩

theorem period_exact (hq : q ∈ U.J.closed) :
    let A := C.model on w δ ε θ U
    A.D.period q (A.phase q) A.L ∧ A.H q ≠ {A.π} := by
  let A := C.model on w δ ε θ U
  have hl : A.L = period C.n := h.period_eq
  have he : A.phase q = C.trace on w δ ε θ q (pulse C.n) := h.phase_eq hq
  change A.D.period q (A.phase q) A.L ∧ A.H q ≠ {A.π}
  rw [Construction.H,he,hl]
  have hc := h.cycle hq
  exact ⟨hc.period_exact (C.values on w δ ε) (pulse C.n),
    hc.different (C.values on w δ ε) (pulse C.n) A.π⟩

theorem sites (hq : q ∈ U.J.closed) :
    (C.model on w δ ε θ U).H q = (Finset.range (period C.n)).image (C.trace on w δ ε θ q) := by
  rw [Construction.H,h.phase_eq hq,show (C.model on w δ ε θ U).L = period C.n from h.period_eq]
  exact (h.cycle hq).sites (C.values on w δ ε) (pulse C.n)

theorem regions : Candidate.regions (C.model on w δ ε θ U) := by
  have hl : 1 < U.L := h.period_eq.symm ▸ long _
  have hk : 0 < U.land := h.landing.symm ▸ land_pos
  have ht : memory C.n+2 ≤ U.land*U.L := by
    rw [h.period_eq,h.landing];have := land_bound C.n;omega
  refine h.family.anchor.regions hl hk ht (fun _ hq => h.period_exact hq) ?_
  intro q hq y hy
  change y ∈ (C.model on w δ ε θ U).H q at hy
  rw [h.sites hq] at hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact h.lands hq i

theorem cost :
    let A := C.model on w δ ε θ U
    ∀ q ∈ U.J.closed, A.D.orbitLoss q (A.H q) = A.cycleCost :=
  h.setting.cost h.room h.family h.period_eq fun _ hq => ⟨_,h.phase_eq hq⟩

theorem prices : Candidate.prices (C.model on w δ ε θ U) := h.family.prices h.cost

end Config
end Competing.Calendar.Circuit
