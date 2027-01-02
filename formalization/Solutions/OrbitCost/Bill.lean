module
public import Solutions.OrbitCost.Ramps

/-! Marker and non-marker formulas for the scalar cost. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ} {A : Hardware (2*n) (memory n)} {S : Scale} {B : Board n} {t : ℝ}

def activation (S : Scale) :=
  1/5 * S.unit + 4/5 * (S.two*S.cost/2)

theorem activation_pos (h : S.Valid) : 0 < activation S := by
  have h1 := h.pos
  have h2 := h.one
  have h3 := h.two
  have h4 := h.low
  unfold activation Scale.unit
  positivity

theorem actual_bill (h : S.Tied A) (hw : A.w = B.w) (t) :
    S.bill A t = B.charge t +
      (clip (B.w (c1 (2*n))) (-t) * S.unit +
      clip (B.w (c2 (2*n))) (-t - B.w (c1 (2*n))) * (S.two*S.cost/2:ℚ)) +
      max (-t-1) 0 * S.cost := by
  rw [Scale.bill,hw,sum_blocks]
  apply congrArg₂ (· + ·) _ rfl
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · have hi' := mem_Iic.mp hi
    have hr : ref i = true := decide_eq_true hi'
    rw [parts,ite_eq_left hr,hr,Bool.not_true]
    rcases hi'.eq_or_lt with rfl|hl
    · rw [show place _ _ _ = D₀ (2*n) (memory n) from rfl,h.passive_free le_rfl]
      simp [upper]
    have he : place (2*n) (memory n) i < D₀ (2*n) (memory n) :=
      place_strict _ _ hl
    rw [h.high he,upper,ite_eq_left hl]
  simp only [parts,ref_one,ref_two,two_ne_one,Bool.false_eq_true,↓reduceIte,sub_zero,
    Bool.not_false,show place (2*n) (memory n) (c1 _) = C₁ (2*n) (memory n) from rfl,
    show place (2*n) (memory n) (c2 _) = C₂ (2*n) (memory n) from rfl,h.least,h.second]

theorem inactive_bill (h : S.Tied A) (hw : A.w = B.w) (ht : 0 ≤ t) :
    S.bill A t = B.charge t := by
  rw [actual_bill h hw]
  simp only [Board.w,B.width₁,B.width₂,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  simp only [clip,max_eq_right (neg_nonpos.mpr ht),
    max_eq_right (show -t-1/5 ≤ 0 by linarith),max_eq_right (show -t-1 ≤ 0 by linarith)]
  norm_num

theorem marker_bill (h : S.Tied A) (hw : A.w = B.w) (hv : B.Valid) (ht : t ≤ -1) :
    S.bill A t = activation S + (-t-1)*S.cost := by
  rw [actual_bill h hw,hv.no_cost (by linarith),zero_add,max_eq_left (by linarith : 0 ≤ -t-1)]
  simp only [Board.w,B.width₁,B.width₂,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [clip,clip,min_eq_left ((show 1/5 ≤ -t by linarith).trans (le_max_left ..)),
    min_eq_left ((show 4/5 ≤ -t-1/5 by linarith).trans (le_max_left ..)),activation]
  push_cast;rfl

namespace Cycle
variable {x : Fin n → ℝ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {q : ℝ}
variable (h : Cycle P w δ ε θ q x)
include h

theorem range (t) :
    reading P w δ ε θ q x t ∈ Set.Icc (-3:ℝ) 12 := by
  unfold reading
  by_cases he : t ≡ 0 [MOD period n]
  · rw [h.scalar.marker he]
    have hh : (δ:ℝ) < 1/10000 := h.scalar.okay.delta.2
    constructor <;> linarith [h.scalar.quota.1,h.scalar.quota.2,h.scalar.spacing.lower]
  constructor <;> linarith [(h.scalar.range he).1,(h.scalar.range he).2]

theorem residual (hs : S.Tied ((P.board w δ).apparatus ε θ)) (t) :
    let A := (P.board w δ).apparatus ε θ
    (A.arm (S.prices _ _)).real.residualAt q 0 (orbit P w δ ε θ q x t) =
      (S.mul:ℝ)*ε*S.bill A (reading P w δ ε θ q x t) := by
  have hy := h.range t
  rw [← h.measured] at hy
  dsimp only
  rw [hs.scalar (h.simplex t) (h.preset t) hy (h.low t),h.measured]
  rfl

end Cycle
end Competing.Calendar
