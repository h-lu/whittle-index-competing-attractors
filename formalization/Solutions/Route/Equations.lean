module
public import Solutions.Route.Types

/-! Raw readings and preclip values for the delayed equations.
The lagged passive sources are the nominal readings. Errors can
include the aggregate discrepancy from measured widths. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Competing.Calendar
variable {n t : ℕ} {B : Board n} {i : Fin n} {v y : ℕ → ℝ} {β : ℝ}

namespace Board
variable (B : Board n)

def residual (β : ℝ) (v y : ℕ → ℝ) t :=
  y t - (B.base v β t + B.passive y t)

def marker (β : ℝ) (v : ℕ → ℝ) t :=
  (B.δ:ℝ) - β - (1+2*(B.δ:ℝ))*mean n v t

def raw (i : Fin n) (z : ℝ) := (z-B.start i)/B.lam

def shift (i : Fin n) (v : ℕ → ℝ) (t) (e : ℝ) :=
  (-(B.level i:ℝ)*(1-heat i v t) + B.η * faint i v t + e)/B.lam

def extInput (i : Fin n) (v : ℕ → ℝ) t :=
  (if B.ext i then 12 else 0 : ℝ) * external i v t

theorem gate_read (i y) : B.z i y = read (B.raw i y) := rfl

theorem recovers (v y β t) : y t = B.base v β t + B.passive y t + B.residual β v y t := by
  rw [residual,add_sub_cancel]

theorem marker_eq (ha : Active (0 : Label n) v t) (y β) :
    y t = B.marker β v t + B.passive y t + B.residual β v y t := by
  conv_lhs => rw [B.recovers v y β t]
  rw [base,ha.marker,add_zero];rfl

theorem slot_eq (ha : Active i.succ v t) (y β) :
    y t = (B.δ:ℝ) - β + B.level i * heat i v t +
      B.lam * B.extInput i v t + B.η * faint i v t +
      B.passive y t + B.residual β v y t := by
  conv_lhs => rw [B.recovers v y β t]
  rw [base,ha.no_sample,ha.slot_loss,extInput,apply_ite Rat.cast]
  push_cast
  split_ifs <;> ring

variable {B}

theorem preclip (h : B.Valid) (safe : B.Safe) (ha : Active i.succ v t)
    (hs : Slots i.succ y t) (β) :
    B.raw i (y t) = B.received (B.gates y) t i.succ -
      (if B.input i then 0 else (B.cost i:ℝ)) + B.extInput i v t +
      B.shift i v t (B.residual β v y t) + 1/2 - β/B.lam := by
  rw [raw,start];push_cast;rw [apply_ite Rat.cast]
  conv_lhs => rw [B.slot_eq ha y β,h.route safe hs]
  rw [shift]
  push_cast
  field_simp [h.lam.ne']
  ring

theorem shift_bound (h : B.Valid) (i : Fin n) {t} (hf : heat i v t = 1)
    {e κ : ℝ} (he : |e| ≤ κ) : |B.shift i v t e| ≤ ((B.η:ℝ)+κ)/B.lam := by
  rw [shift,hf,sub_self,mul_zero,zero_add,abs_div,abs_of_pos h.lam]
  refine div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add ?_ he)) h.lam.le
  rw [abs_of_nonneg (mul_nonneg h.eta.1.le (faint_unit ..).1)]
  exact mul_le_of_le_one_right h.eta.1.le (faint_unit ..).2

end Board

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {w δ : ℚ}

theorem Valid.marker_eq (h : C.Valid) (hv : (C.layout.board w δ).Valid)
    (hs : (C.layout.board w δ).Safe) (ha : Active (0 : Label C.n) v t)
    (hr : Slots (0 : Label C.n) y t) (β) :
    let B := C.layout.board w δ
    y t = B.marker β v t + (w:ℝ)/4 * takeAt (B.gates y) t 0 false C.output +
      B.residual β v y t := by
  dsimp only
  conv_lhs => rw [Board.marker_eq _ ha y β,hv.route hs hr,h.return_sum]
  change _ + (w:ℝ)*_ + _ = _
  ring

theorem Valid.sent_zero (h : C.Valid) (x) {i} (hi : C.group i = C.inp) (b) :
    C.send x i b = 0 := by simp [send,fun j => h.no_input j i b hi]

theorem Valid.input_eq (h : C.Valid) (hv : (C.layout.board w δ).Valid)
    (hs : (C.layout.board w δ).Safe) {i : Fin C.n} (hi : C.group i = C.inp)
    (hx : C.ext C.inp = false) (ha : Active i.succ v t) (hr : Slots i.succ y t) (β : ℝ) :
    let B := C.layout.board w δ
    B.raw i (y t) = 1/2 - β/w + B.shift i v t (B.residual β v y t) := by
  dsimp only
  rw [Board.preclip hv hs ha hr,C.slot_sum,h.sent_zero _ hi,h.sent_zero _ hi,Board.extInput]
  have h1 : (C.layout.board w δ).input i = true := decide_eq_true hi
  have h2 : (C.layout.board w δ).ext i = false := by
    change C.ext (C.group i) = _
    rw [hi,hx]
  rw [h1,h2,ite_eq_left rfl,ite_eq_right (by decide)]
  change _ + _ + _ - β/(w:ℝ) = _
  ring

end Circuit
end Competing.Calendar
