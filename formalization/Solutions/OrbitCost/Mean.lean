module
public import Solutions.OrbitCost.Scale
public import Solutions.Optimizer.OrbitSlack

/-! Exact cost of the actual periodic orbit. The sum of Bellman
slacks computes relaxation loss. The finite-population optimality
gap requires the separate hard-budget comparison. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ} {B : Board n} {w δ ε : ℚ} {q : ℝ} {θ : Trim n}

theorem Board.Built.parameter (h : B.Built ε θ)
    (hq : 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*B.δ/20) :
    (B.apparatus ε θ).β q ∈ Set.Icc 0 ((B.δ:ℝ)/20) :=
  ⟨div_nonneg (sub_nonneg.mpr hq.1) h.legal.eps_real.le,(le_abs_self _).trans (h.quota hq)⟩

namespace Circuit
variable {X : Type} [Fintype X] (C : Circuit X) (on : X → Bool)

abbrev rig (w δ ε θ) := (C.layout.board w δ).apparatus ε θ
def values (w δ ε) :=
  (C.layout.board w δ).indices (C.pool C.tape) (C.multiplier on w δ ε)
def model (w δ ε θ U) :=
  (C.layout.board w δ).model ε θ (C.pool C.tape) (C.multiplier on w δ ε) U
def settingAt (w δ ε θ) (q : ℝ) :=
  C.state on w ((C.rig w δ ε θ).β q)
def trace (w δ ε θ) (q : ℝ) :=
  orbit C.layout w δ ε θ q (C.settingAt on w δ ε θ q)
def inBand (δ ε : ℚ) (q : ℝ) := 1/2 ≤ q ∧ q ≤ 1/2 + (ε:ℝ)*δ/20

namespace Setting
variable {C on} {θ : Trim C.n} (h : C.Setting on) (hp : C.layout.Room w δ)
    (hb : (C.layout.board w δ).Built ε θ)
include h hp hb

theorem cycle (hq : inBand δ ε q) :
    Cycle C.layout w δ ε θ q (C.settingAt on w δ ε θ q) :=
  ⟨hb,h.pattern hp (hb.parameter hq)⟩

theorem sum_residual (hq : inBand δ ε q) :
    let D := ((C.rig w δ ε θ).arm (C.values on w δ ε)).real
    let E := (range (period C.n)).image (C.trace on w δ ε θ q)
    ∑ x ∈ E, D.residualAt q 0 x = (period C.n:ℝ) + 1 := by
  have hc := h.cycle hp hb hq
  have hd := hb.tied (h.valid.tape w δ) (h.factor_pos hp hb)
  have hi : Set.InjOn (C.trace on w δ ε θ q) (↑(range (period C.n))) := by
    simpa only [Nat.zero_add,trace] using hc.distinct 0
  dsimp only
  rw [sum_image hi,← h.normalized hp hb (hb.parameter hq),mul_sum]
  exact sum_congr rfl fun t _ => hc.residual hd t

variable {U : SetUp C.n}
variable (hf : (C.layout.board w δ).Family ε θ (C.pool C.tape) (C.multiplier on w δ ε) U)
include hf
omit hb

theorem loss (hq : q ∈ U.J.closed) (t : ℕ) :
    let D := (C.model on w δ ε θ U).D
    D.orbitLoss q (D.sites q (C.trace on w δ ε θ q t) (period C.n)) =
      1 + 1/(period C.n:ℝ) := by
  let D := (C.model on w δ ε θ U).D
  have hq' : inBand δ ε q := hf.band _ hq
  have hc := h.cycle hp hf.device hq'
  have hD : D.orbit q (D.sites q (C.trace on w δ ε θ q t) (period C.n)) :=
    ⟨_,_,hc.period_exact (C.values on w δ ε) t,rfl⟩
  have hv : D.relaxed q = (D.gh 0).1 + 0*q := by
    rw [zero_mul,add_zero];exact hf.anchor.gain hq
  have hs := hD.sum_residual hf.anchor.good.1 (Set.Ioo_subset_Icc_self (hf.interval.inside01 hq)) hv
  have he : D.sites q (C.trace on w δ ε θ q t) (period C.n) =
      (range (period C.n)).image (C.trace on w δ ε θ q) := hc.sites (C.values on w δ ε) t
  have ht : ((range (period C.n)).image (C.trace on w δ ε θ q)).card = period C.n := hc.count
  have hz : (period C.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (length_pos _).ne'
  rw [he,ht] at hs
  have hsum : ∑ x ∈ (range (period C.n)).image (C.trace on w δ ε θ q), D.residualAt q 0 x =
      (period C.n:ℝ) + 1 := h.sum_residual hp hf.device hq'
  rw [hsum] at hs
  apply mul_left_cancel₀ hz
  change _ * D.orbitLoss q (D.sites _ _ _) = _
  rw [he,← hs,mul_add,mul_one,mul_div_cancel₀ _ hz]

theorem cost (hl : U.L = period C.n)
    (he : ∀ q ∈ U.J.closed, ∃ t, (C.model on w δ ε θ U).phase q = C.trace on w δ ε θ q t) :
    let A := C.model on w δ ε θ U
    ∀ q ∈ U.J.closed, A.D.orbitLoss q (A.H q) = A.cycleCost := by
  intro A q hq
  obtain ⟨t,ht⟩ := he q hq
  have hc : A.L = period C.n := hl
  change A.phase q = _ at ht
  rw [Construction.H,Construction.cycleCost,ht,hc]
  exact h.loss hp hf hq t

end Setting
end Circuit
end Competing.Calendar
