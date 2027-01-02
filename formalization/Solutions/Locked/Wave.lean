module
public import Solutions.Locked.Mask

/-! The scalar wave is computed from the entire prescribed command
history, also on the blank dates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u r : ℕ} {i : Fin n} {x : Fin n → ℝ} {B : Board n}

theorem Board.Valid.emitted_bound (h : B.Valid)
    {x : ℕ → Fin n → ℝ} (hx : ∀ t i, x t i ∈ Set.Icc (0:ℝ) 1) (t) :
    |B.emitted x t| ≤ star n := by
  rw [emitted,sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h.sum_slopes)
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (hx _ _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx _ _).2

namespace Board
variable (B : Board n) (β : ℝ) (x : Fin n → ℝ)

def wave (t : ℕ) :=
  B.base (full n) β (t+span n) + B.lam * B.emitted (mask x) (t+span n)

theorem wave_value (he : u ≡ t [MOD period n]) (hu : span n ≤ u) :
    B.wave β x t = B.base (full n) β u + B.lam * B.emitted (mask x) u := by
  have hh (k : Step n) := back_same (le_add_self : span n ≤ t+span n) hu
    ((later n t).trans he.symm) k
  simp only [wave,base,loss,mean,emitted,fun k => full_cyclic n (hh k),fun k => mask_cyclic x (hh k)]

theorem wave_cyclic : cyclic n (B.wave β x) := by
  intro t u he
  exact B.wave_value β x ((later n u).trans he.symm) le_add_self

variable {B x}

theorem Valid.direct_wave (h : B.Valid) (he : t ≡ slot i.succ [MOD period n]) :
    B.wave β x t = B.δ - β + (B.level i:ℝ) + (if B.ext i then 12*B.lam else 0 : ℚ) +
      B.lam * (∑ j, (B.W j (i.succ,false):ℝ)*x j) := by
  have hh := (later n t).trans he
  have hl : t + span n ≡ lift n false + slot i.succ [MOD period n] := by simpa [lift]
  rw [wave,B.base_direct β le_add_self hh,h.mask_eq x le_add_self hl]
  ring

theorem Valid.marker_wave (h : B.Valid) (he : t ≡ 0 [MOD period n]) :
    B.wave β x t = -1 - (B.δ:ℝ) - β + B.lam * (∑ j, (B.W j (0,false):ℝ)*x j) := by
  have hh := (later n t).trans he
  have hl : t + span n ≡ lift n false + slot (0 : Label n) [MOD period n] := by simpa [lift]
  rw [wave,B.base_zero β le_add_self hh,h.mask_eq x le_add_self hl]

theorem Valid.opposite_wave (h : B.Valid) (he : t ≡ half n [MOD period n]) :
    B.wave β x t = B.δ - β + B.lam * (∑ j, (B.W j (0,true):ℝ)*x j) := by
  have hh := (later n t).trans he
  have hl : t + span n ≡ lift n true + slot (0 : Label n) [MOD period n] := by simpa [lift]
  rw [wave,B.base_opposite β le_add_self hh,h.mask_eq x le_add_self hl]

theorem Valid.weak_wave (h : B.Valid) (he : t ≡ half n + slot i.succ [MOD period n]) :
    B.wave β x t = B.δ - β + B.η + B.lam * (∑ j, (B.W j (i.succ,true):ℝ)*x j) := by
  have hh := (later n t).trans he
  rw [wave,B.base_weak β le_add_self hh,h.mask_eq x le_add_self
    (d := true) (z := i.succ) hh]

theorem Valid.adjust (h : B.Valid) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ht : span n ≤ u) (he : u ≡ t [MOD period n]) :
    |B.wave β x t - B.base (full n) β u| ≤ star n * (B.lam:ℝ) := by
  rw [B.wave_value β x he ht,add_sub_cancel_left,abs_mul,abs_of_pos h.lam,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.emitted_bound (mask_bounds hx) _) h.lam.le

theorem residual_zero (hg : B.gates (B.wave β x) = mask x) (ht : span n ≤ t) :
    B.residual β (full n) (B.wave β x) t = 0 := by
  rw [residual,B.passive_eq,hg,B.wave_value β x Nat.ModEq.rfl ht,sub_self]

end Board
end Competing.Calendar
