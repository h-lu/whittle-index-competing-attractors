module
public import Solutions.Chance.Tilt

/-! Transporting exceptional sets through a density with a second moment bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

open Real
variable {μ : Chance X} (d : Density μ)

theorem Density.bad {p : X → Prop} {B a : ℝ} (ha : 0 < a)
    (hd : μ.E (fun x => d.w x ^ 2) ≤ B) :
    d.law.pr p ≤ (B/a + a * μ.pr p)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right hd ha.le) _)
  rw [pr,Density.eval,← μ.right,← μ.div,pr,← μ.mul,← μ.add]
  refine μ.mono fun x => ?_
  by_cases hx : p x
  · rw [yes hx,mul_one,mul_one,← sub_le_iff_le_add,le_div_iff₀ ha]
    nlinarith [sq_nonneg (d.w x - a)]
  rw [no hx,mul_zero,mul_zero,zero_mul,add_zero]
  exact div_nonneg (sq_nonneg _) ha.le

theorem Density.rare {p : X → Prop} {B A t : ℝ}
    (hd : μ.E (fun x => d.w x ^ 2) ≤ B) (hp : μ.pr p ≤ A/exp t) :
    d.law.pr p ≤ (B+A)/2 / exp (t/2) := by
  refine (d.bad (exp_pos (t/2)) hd).trans ?_
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hp (exp_pos _).le) _) (by norm_num)) ?_
  have he : exp t = exp (t/2) * exp (t/2) := by rw [← exp_add,add_halves]
  rw [he]
  field_simp
  linarith

end Chance
end Competing
