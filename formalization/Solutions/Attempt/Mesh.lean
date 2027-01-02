module
public import Solutions.Attempt.Pack

/-! Deterministic arithmetic for a short fraction of the waiting time. Here x will be 1/N. All constants are independent of the implemented quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

namespace Short
variable {x v w g m j z f y : ℝ}

structure Mesh (x v w g m j z f : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ 1
  rate : 0 < v
  rare : v ≤ x^2
  width : 1 ≤ w
  guard : 0 ≤ g
  warm : 0 ≤ m
  room : g < w
  narrow : g+m ≤ x*(w-g)
  count : 0 ≤ j
  many : x ≤ j*v
  few : j*v ≤ x+v
  fade : 0 ≤ z
  little : w^2*z ≤ x^2
  fail : f ≤ x*v

namespace Mesh
variable (h : Mesh x v w g m j z f)
include h

theorem step : j*v ≤ 2*x := by
  nlinarith [h.few,h.rare,h.small,h.pos]

theorem height : j*(w+m)*v/(w-g) ≤ x+3*x^2 := by
  have hp := h.count
  have hv := h.rate
  have hw := sub_pos.mpr h.room
  have ho : w+m ≤ (1+x)*(w-g) := by linarith [h.narrow]
  rw [div_le_iff₀ hw]
  calc
    _ = j*v*(w+m) := by ring
    _ ≤ j*v*((1+x)*(w-g)) := mul_le_mul_of_nonneg_left ho (by positivity)
    _ = (j*v+j*v*x)*(w-g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      nlinarith [h.few,h.rare,mul_le_mul_of_nonneg_right h.step h.pos.le]) hw.le

theorem slide : v + j*(w+m)*v/(w-g) ≤ x+4*x^2 := by linarith [h.height,h.rare]

theorem reverse (hr : y ≤ v*x) : y + j*(w+m)*y/(w-g) ≤ 5*x^2 := by
  have hp := h.count
  have hw : 0 < w := by linarith [h.width]
  have hm := h.warm
  calc
    _ ≤ v*x + j*(w+m)*(v*x)/(w-g) := add_le_add hr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (sub_pos.mpr h.room).le)
    _ = (v + j*(w+m)*v/(w-g))*x := by ring
    _ ≤ (x+4*x^2)*x := mul_le_mul_of_nonneg_right h.slide h.pos.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h.small (sq_nonneg x)]

theorem edge : v + j*(w+m)*(2*w*(v*z)) ≤ 9*x^2 := by
  have hm : w+m ≤ 2*w := by
    linarith [h.narrow,mul_le_of_le_one_left (sub_pos.mpr h.room).le h.small,h.guard]
  have hw : 0 < w := by linarith [h.width]
  have hp := h.count
  have hv := h.rate
  have hz := h.fade
  have hs : j*v ≤ 2 := by linarith [h.step,h.small]
  refine le_trans (b := x^2 + 4*2*x^2) (add_le_add h.rare (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hp)
    (by positivity) |>.trans ?_)) ?_
  · exact le_trans (by ring_nf;exact le_rfl : j*(2*w)*(2*w*(v*z)) ≤ 4*(j*v)*(w^2*z))
      (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) h.little (by positivity) (by norm_num))
  linarith

theorem lower (hy : 0 ≤ y) :
    y*x-8*y^2*x^2 ≤ j*(y*(v-y*(w*(v*z)+f))-j*(y*(y*(v*v)))) := by
  have hw := h.width
  have hz := h.fade
  have hp := h.pos
  have hj := h.count
  have hv := h.rate
  have hl : w*z ≤ x := by
    nlinarith [mul_le_mul_of_nonneg_right (show w ≤ w^2 by nlinarith) hz,
      h.little,h.small]
  have hs : j*(w*(v*z)+f) ≤ 4*x^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ j*v by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h.fail hj
    nlinarith [mul_le_mul_of_nonneg_right h.step hp.le]
  have ht := mul_self_le_mul_self (by positivity) h.step
  linarith [mul_le_mul_of_nonneg_left h.many hy,
    mul_le_mul_of_nonneg_left hs (sq_nonneg y),mul_le_mul_of_nonneg_left ht (sq_nonneg y)]

end Mesh
end Short

end Attempt
end Competing
