module
public import Solutions.OrbitCost.Moving

/-! Sum marker and slot costs in one period. All other dates have
zero slack. The input, tape and first-low slopes cancel exactly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ}

theorem reduce_period (f : ℕ → ℝ)
    (hz : ∀ t < period n, t ≠ 0 → (∀ i : Fin n, t ≠ slot i.succ) → f t = 0) :
    ∑ t ∈ range (period n), f t = f 0 + ∑ i : Fin n, f (slot i.succ) := by
  have hs : univ.image (slot (n := n)) ⊆ range (period n) := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (period_lt _)
  rw [← sum_subset hs,sum_image (increasing n).injective.injOn,Fin.sum_univ_succ,slot_zero]
  intro a ha he
  apply hz _ (mem_range.mp ha)
  · exact fun h => he (mem_image.mpr ⟨0,mem_univ _,(slot_zero n).trans h.symm⟩)
  exact fun i h => he (mem_image.mpr ⟨i.succ,mem_univ _,h.symm⟩)

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool} {w δ ε : ℚ}
    {θ : Trim C.n} {β : ℝ} {z : ℚ}

def tapeFee (C : Circuit X) (w δ) :=
  (C.layout.board w δ).fee (C.pool C.tape)

def daily (C : Circuit X) (on) (w δ ε θ z) (β : ℝ) (t) :=
  let B := C.layout.board w δ
  (B.weights (C.pool C.tape) z).bill (B.apparatus ε θ) (C.schedule on w δ β t)

def charges (C : Circuit X) (on) (w δ) (β : ℝ) :=
  ∑ j : Fin C.n, (C.layout.board w δ).charge (C.schedule on w δ β (slot j.succ))

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hq : β ∈ Set.Icc 0 ((δ:ℝ)/20))
include h hp hq

theorem compensation_eq : C.charges on w δ β + C.tapeFee w δ * β = C.charges on w δ 0 := by
  have he (j : Fin C.n) := h.change hp hq (j := j) Nat.ModEq.rfl
  have ht := sum_congr (s₁ := univ) rfl fun j _ => he j
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter] at ht
  have hv := (C.layout.board w δ).identity (C.pool C.tape) β
  rw [C.input_pool] at hv
  unfold charges tapeFee
  unfold pool at hv ⊢
  linarith

variable (hb : (C.layout.board w δ).Built ε θ) (hz : 0 < z)
include hb hz

theorem bill_positive {t} (ht : ¬ t ≡ 0 [MOD period C.n]) :
    C.daily on w δ ε θ z β t =
      (C.layout.board w δ).charge (C.schedule on w δ β t) :=
  inactive_bill (hb.tied (h.valid.tape ..) hz) (B := C.layout.board w δ) rfl
    ((h.pattern hp hq).range ht).1.le

theorem bill_zero :
    C.daily on w δ ε θ z β 0 = activation ((C.layout.board w δ).weights (C.pool C.tape) z) +
      ((δ:ℝ)+β)*C.tapeFee w δ := by
  have he : C.schedule on w δ β 0 = -1 - (δ:ℝ) - β := (h.pattern hp hq).marker Nat.ModEq.rfl
  rw [daily,marker_bill (hb.tied (h.valid.tape ..) hz) (B := C.layout.board w δ)
    rfl hb.valid (by linarith [hp.lower,hq.1]),he,show -(-1-(δ:ℝ)-β)-1 = δ+β by ring]
  rfl

theorem sum_bill :
    ∑ t ∈ range (period C.n), C.daily on w δ ε θ z β t =
      activation ((C.layout.board w δ).weights (C.pool C.tape) z) +
      (δ:ℝ)*C.tapeFee w δ + C.charges on w δ 0 := by
  rw [reduce_period]
  · have he := h.bill_zero hp hq hb hz
    rw [he]
    have hf (i : Fin C.n) := h.bill_positive hp hq hb hz (slot_ne_zero i)
    simp only [hf]
    change _ + C.charges on w δ β = _
    linarith [h.compensation_eq hp hq]
  intro t ht ht' he
  have hn : ¬ t ≡ 0 [MOD period C.n] :=
    fun h => ht' (h.eq_of_lt_of_lt ht (length_pos _))
  have hh (i : Fin C.n) : ¬ t ≡ slot i.succ [MOD period C.n] :=
    fun h => he i (h.eq_of_lt_of_lt ht (period_lt _))
  rw [h.bill_positive hp hq hb hz hn,hb.valid.no_cost]
  have hv : C.schedule on w δ β t < 7 := ((h.pattern hp hq).elsewhere hn hh).2
  linarith

end Setting
end Circuit
end Competing.Calendar
