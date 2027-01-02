module
public import Solutions.Design.Balance

/-! Common conclusions about a priced device. The orbit normalization
remains separate from price ordering and slack minimization. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Competing.Candidate
namespace Competing.Calendar.Board
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {T : Finset (Fin n)}
  {z : ℚ} {U : SetUp n}

def model (B : Board n) (ε : ℚ) (θ : Trim n) (T : Finset (Fin n)) (z : ℚ) (U : SetUp n) :=
  (B.apparatus ε θ).pack (B.indices T z) U

structure Family (B : Board n) (ε : ℚ) (θ : Trim n) (T : Finset (Fin n)) (z : ℚ)
    (U : SetUp n) : Prop where
  device : B.Built ε θ
  copies : 2*T.card < B.inputs.card
  factor : 0 < z
  interval : U.J.nontrivial
  pos : 0 < U.radius
  thin : U.radius ≤ ε*B.δ/2
  band : ∀ q ∈ U.J.closed, 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*B.δ/20

namespace Family
variable (h : B.Family ε θ T z U)
include h

theorem realized :
    let C := B.model ε θ T z U
    C.arm.good ∧ C.D.bounded ∧ ∀ i, C.D.index i = B.indices T z i :=
  h.device.realize h.copies h.factor

theorem scale : (B.apparatus ε θ).Scaled (B.table.excess ε) U :=
  h.device.valid.fits.scaled h.device.slow h.device.trim h.band h.thin

theorem anchor :
    Anchor (B.model ε θ T z U) h.device.legal.Q (memory n+2) (1-64*(ε:ℝ)) :=
  h.device.legal.common h.scale h.device.slopes ((h.device.tied h.copies h.factor).numbers.strict ..)
    ((B.weights T z).base_zero ..) h.interval h.pos

theorem bounds :
    Band (B.model ε θ T z U) ε B.δ := by
  have hh := h.device.legal.band h.scale (B.indices T z)
  rw [← excess_eq B.table ε θ,h.device.offset] at hh
  exact hh

theorem prices (hc : let C := B.model ε θ T z U
    ∀ q ∈ C.J.closed, C.D.orbitLoss q (C.H q) = C.cycleCost) :
    Candidate.prices (B.model ε θ T z U) := by
  have ha := h.anchor
  have hs := h.device.tied h.copies h.factor
  have hb := h.bounds
  refine ⟨neighbors ..,ha.zero,Arm.gh_bellman ha.good.1 ha.good.standard.2.1 _,
    ha.value,?_,hs.positive,fun _ hi => hs.compare hi,fun q hq =>
      ⟨by linarith [(ha.margins q hq).2,ha.rad],ha.split hq ha.here,ha.supports hq,hc q hq⟩⟩
  linarith [hb.center,hb.size.2,hb.small]

theorem zone (hc : let C := B.model ε θ T z U
    ∀ q ∈ C.J.closed, C.D.orbitLoss q (C.H q) = C.cycleCost)
    (hr : regions (B.model ε θ T z U))
    (ht : (U.triggerRadius:ℝ) + 2*ε*B.δ < tv (realVec U.center) (B.apparatus ε θ).π) :
    let C := B.model ε θ T z U
    Capacity.Zone C h.device.legal.Q (memory n+2) (fun q => (1+(ε:ℝ))*(C.a-q))
      ((ε:ℝ)*(ε*B.δ/2)^2) :=
  h.bounds.zone h.anchor (h.prices hc) hr ht

theorem comparison {τ m} (f : Stable B 0 τ m) (hc : let C := B.model ε θ T z U
    ∀ q ∈ C.J.closed, C.D.orbitLoss q (C.H q) = C.cycleCost)
    (hr : regions (B.model ε θ T z U))
    (ht : (U.triggerRadius:ℝ) + 2*ε*B.δ < tv (realVec U.center) (B.apparatus ε θ).π) :
    let C := B.model ε θ T z U
    ∃ c, permanentComparison C C.J.closed C.Vstar c :=
  (h.zone hc hr ht).compare (h.device.lands f _ h.band)

end Family
end Competing.Calendar.Board
