module
public import Solutions.OrbitCost.Sum

/-! Compute the positive single-period payment by rational arithmetic
at the left endpoint. Choose a single multiplier for the entire band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar

namespace Board
def chargeQ {n : ℕ} (B : Board n) (s : ℚ) :=
  ∑ i ∈ Iic (d0 (2*n)),
    min (B.width i) (max (s - ∑ k ∈ Ioc i (d0 (2*n)), B.width k) 0) * upper i

theorem cast_charge {n : ℕ} (B : Board n) (s : ℚ) : (B.chargeQ s:ℝ) = B.charge s := by
  unfold chargeQ charge clip tail w
  push_cast
  rfl
end Board

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ ε : ℚ}
    {θ : Trim C.n} {β : ℝ} {z : ℚ}

def totalQ (C : Circuit X) (on) (w δ : ℚ) :=
  let B := C.layout.board w δ
  activation (B.weights (C.pool C.tape) 1) + δ*C.tapeFee w δ +
    ∑ j : Fin C.n, B.chargeQ (B.start j + w*C.score on (C.group j))

def multiplier (C : Circuit X) (on) (w δ ε : ℚ) :=
  ((period C.n:ℚ)+1)/(ε * C.totalQ on w δ)

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hb : (C.layout.board w δ).Built ε θ)
include h hp

theorem cast_total (z) : (C.totalQ on w δ:ℝ) =
    activation ((C.layout.board w δ).weights (C.pool C.tape) z) +
    (δ:ℝ)*C.tapeFee w δ + C.charges on w δ 0 := by
  rw [totalQ,charges]
  push_cast
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)
  rw [Board.cast_charge,h.own hp ⟨le_rfl,by linarith [hp.lower]⟩ j Nat.ModEq.rfl,
    zero_div,C.pre_affine,mul_zero,sub_zero]
  push_cast
  rfl

theorem total_pos : 0 < C.totalQ on w δ := by
  have hv := (h.pattern hp (β := 0) ⟨le_rfl,by linarith [hp.lower]⟩).okay
  have ht := h.valid.tape w δ
  have hi : 0 < C.tapeFee w δ := Board.positive ht
  rw [← Rat.cast_pos (K := ℝ),h.cast_total hp 1]
  exact add_pos_of_pos_of_nonneg (add_pos (Rat.cast_pos.mpr
    (activation_pos (hv.weights_valid ht zero_lt_one))) (mul_pos hp.lower (Rat.cast_pos.mpr hi)))
    (sum_nonneg fun _ _ => hv.nonneg _)

include hb

theorem factor_pos : 0 < C.multiplier on w δ ε := by
  have he : 0 < ε := hb.legal.eps
  exact div_pos (by positivity) (mul_pos he (h.total_pos hp))

theorem normalized (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20)) :
    let z := C.multiplier on w δ ε
    (z:ℝ)*ε * (∑ t ∈ range (period C.n), C.daily on w δ ε θ z β t) = (period C.n:ℝ) + 1 := by
  dsimp only
  rw [h.sum_bill hp hq hb (h.factor_pos hp hb),← h.cast_total hp]
  have he : (ε:ℝ) ≠ 0 := (Rat.cast_pos.mpr (show 0 < ε from hb.legal.eps)).ne'
  have ht : (C.totalQ on w δ:ℝ) ≠ 0 := (Rat.cast_pos.mpr (h.total_pos hp)).ne'
  rw [multiplier]
  push_cast
  field_simp

end Setting
end Circuit
end Competing.Calendar
