module
public import Solutions.Locked.Clock

/-! One-marker baseline values on all four types of non-marker
residue. The history includes the whole memory. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t r : ℕ} {i : Fin n}

theorem weak_lt (i : Fin n) : half n + slot i.succ < period n := by
  unfold period;have := slot_lt i.succ;omega

theorem weak_pos (i : Fin n) : 0 < half n + slot i.succ := by have := half_pos n;omega

theorem one_read : read 1 = 1 := read_one le_rfl
theorem one_g₁ : g₁ 1 = 1 := read_one (by norm_num)
theorem one_g₂ : g₂ 1 = 1 := read_one (by norm_num)

namespace Board
variable (B : Board n) (β : ℝ) (ht : span n ≤ t)
include ht

theorem base_zero (he : t ≡ 0 [MOD period n]) :
    B.base (full n) β t = -1 - (B.δ:ℝ) - β := by
  have ha : Active (0 : Label n) (full n) t := by
    intro k hk
    rw [full_recent ht,show t%period n = 0 by simpa [Nat.ModEq] using he] at hk
    split at hk
    next hz => rw [hz,slot_zero]
    contradiction
  rw [base,ha.marker,mean_full ht,full,ite_eq_left he];ring

theorem base_direct (he : t ≡ slot i.succ [MOD period n]) :
    B.base (full n) β t = B.δ - β +
      (B.level i + (if B.ext i then 12*B.lam else 0 : ℚ) : ℝ) := by
  refine full_base B ht (period_lt _) he ?_ (slot_pos _) β
  intro k hk
  rw [damp_positive B (by rw [hk];exact slot_pos _),c_direct B hk,one_g₁,one_g₂,mul_one,mul_one]

theorem base_weak (he : t ≡ half n + slot i.succ [MOD period n]) :
    B.base (full n) β t = B.δ - β + (B.η:ℝ) := by
  refine full_base B ht (weak_lt i) he ?_ (weak_pos _) β
  intro k hk
  rw [damp_positive B (by rw [hk];exact weak_pos _),c_weak B hk,one_read,mul_one]

theorem base_opposite (he : t ≡ half n [MOD period n]) :
    B.base (full n) β t = B.δ - β := by
  conv_rhs => rw [← add_zero ((B.δ:ℝ) - β)]
  refine full_base B ht (by unfold period;have := half_pos n;omega) he ?_ (half_pos n) β
  intro k hk
  rw [damp_positive B (by rw [hk];exact half_pos _),c_opposite B hk,zero_div]

theorem base_blank (hr : r < period n) (he : t ≡ r [MOD period n]) (ho : mode n r = .other) :
    B.base (full n) β t = B.δ - β + 4 := by
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro hz;rw [hz,mode_marker] at ho;contradiction)
  refine full_base B ht hr he ?_ hp β
  intro k hk
  rw [damp_positive B (by rw [hk];exact hp),c_blank B (by rw [hk,ho]),one_read];norm_num

end Board
end Competing.Calendar
