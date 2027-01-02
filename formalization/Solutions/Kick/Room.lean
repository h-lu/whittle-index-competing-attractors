module
public import Solutions.Kick.Date

/-! The selected site is strictly inside the neutral controller
interval, with room for the whole first C controller. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar
variable {n t : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {q : ℝ} {x : Fin n → ℝ}

namespace Cycle
variable (h : Cycle P w δ ε θ q x)
include h

theorem pulse_read (ht : t ≡ pulse n [MOD period n]) :
    let A := (P.board w δ).apparatus ε θ
    A.y q (orbit P w δ ε θ q x t) ∈ Set.Ioo (3:ℝ) 6 := by
  let A := (P.board w δ).apparatus ε θ
  have he := abs_le.mp (h.built.valid.adjust (A.β q) h.scalar.bounds le_add_self (later n t))
  rw [Board.base_blank _ _ le_add_self (pulse_lt _) ((later n t).trans ht)
    (pulse_blank n).mode_other] at he
  change -(star n*(w:ℝ)) ≤ reading P w δ ε θ q x t - ((δ:ℝ)-A.β q+4) ∧
    reading P w δ ε θ q x t - ((δ:ℝ)-A.β q+4) ≤ star n*(w:ℝ) at he
  have hv : A.β q ∈ Set.Icc 0 ((δ:ℝ)/20) := h.scalar.quota
  have hd : (δ:ℝ) < 1/10000 := h.built.valid.delta.2
  dsimp only
  rw [h.measured]
  constructor <;> linarith [hv.1,hv.2,h.scalar.spacing.lower,h.scalar.spacing.budget]

theorem room : Memory.room q (orbit P w δ ε θ q x (Kick.date n)) := by
  have hh := h.pulse_read (Kick.phase n)
  refine h.built.legal.has_room (h.preset _) (by linarith [hh.1]) ?_
  have hs : 8 ≤ ((P.board w δ).apparatus ε θ).w (d0 (2*n)) := by
    change 8 ≤ ((P.board w δ).width (d0 (2*n)):ℝ)
    rw [Board.width₀];exact_mod_cast h.built.valid.enough
  linarith [hh.2]

theorem acts :
    let i := C₁ (2*n) (memory n)
    let z := orbit P w δ ε θ q x (pulse n)
    0 < |ranked (kick (2*n) (memory n)) q z i - Arm.allocation q z i| := by
  have hr := h.room
  rw [h.periodic (Kick.phase n)] at hr
  dsimp only
  rw [Memory.intervention hr (h.simplex _)]
  rw [show C₁ (2*n) (memory n) = place (2*n) (memory n) (c1 (2*n)) from rfl,h.preset]
  exact mul_pos h.built.legal.eps_real (Rat.cast_pos.mpr (h.built.legal.widths _))

theorem apart (hq : 1/2 ≤ q) :
    let A := (P.board w δ).apparatus ε θ
    2*(ε:ℝ) < tv (orbit P w δ ε θ q x (pulse n)) A.π := by
  let A := (P.board w δ).apparatus ε θ
  let z := orbit P w δ ε θ q x (pulse n)
  have he : 0 < (ε:ℝ) := h.built.legal.eps_real
  have hs := h.built.legal.cutoff q (x := z)
  rw [scan_eq,show (P.board w δ).apparatus ε θ = A from rfl,show A.ε = ε from rfl] at hs
  have hr : 3 < A.y q z := (h.pulse_read Nat.ModEq.rfl).1
  have hd : (δ:ℝ) < 1/10000 := h.built.valid.delta.2
  have hv : through A.π (D₀ (2*n) (memory n)) = 1/2+(ε:ℝ)*δ := by
    rw [h.built.legal.center_real h.built.balanced,h.built.offset];rfl
  have ht : through z (D₀ (2*n) (memory n)) - through A.π (D₀ (2*n) (memory n)) ≤ tv z A.π :=
    (h.simplex (pulse n)).through_tv h.built.legal.simplex (D₀ (2*n) (memory n))
  change 2*(ε:ℝ) < tv z A.π
  linarith [mul_lt_mul_of_pos_left hr he,mul_lt_mul_of_pos_left hd he]

end Cycle
end Competing.Calendar
