module
public import Solutions.Find.Margin

/-! Computable joint propagation bounds. A single factor works
for all the prefix rankings, including the pulse. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory


def gain (d : ℕ) := 2 * flowL d + 2

theorem gain_one (d : ℕ) : (1:ℝ) ≤ gain d := by
  unfold gain;push_cast;linarith [flowL_pos d]

variable {d : ℕ} {D : Arm d} {q r s : ℝ} {x y : V d}

theorem Arm.propagate (h : D.Stochastic) (hx : tv x y ≤ s)
    (hq : |q-r| ≤ s) (t : ℕ) :
    tv ((D.fluid q)^[t] x) ((D.fluid r)^[t] y) ≤ (gain d:ℝ)^t*s := by
  induction t with
  | zero => simpa
  | succ t ih =>
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (gain_one d) (n := t))
      ((abs_nonneg _).trans hq)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    refine (Arm.flow_bound h ..).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add ((hq.trans' le_rfl).trans (by simpa using hh)) ih)
      (flowL_pos d).le) ?_
    have hs := (tv_nonneg _ _).trans ih
    rw [← two_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs
    conv_rhs => unfold gain
    push_cast;linarith

theorem Arm.propagate_le (h : D.Stochastic) (hx : tv x y ≤ s)
    (hq : |q-r| ≤ s) {t k : ℕ} (ht : t ≤ k) :
    tv ((D.fluid q)^[t] x) ((D.fluid r)^[t] y) ≤ (gain d:ℝ)^k*s :=
  (propagate h hx hq t).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (gain_one _) ht) ((tv_nonneg ..).trans hx))

theorem simplex.prefix_distance (hx : simplex x) (hy : simplex y) (i : State d) :
    |through x i - through y i| ≤ tv x y := by
  have he := hy.through_tv hx i
  rw [tv_symm] at he
  exact abs_le.mpr ⟨by linarith,hx.through_tv hy i⟩

namespace Calendar
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {v : Values n} {x y : Space n}

theorem Board.Built.measure_bound (h : B.Built ε θ) (hx : simplex x) (hy : simplex y)
    (hd : tv x y ≤ s) (hq : |q-r| ≤ s) {k t : ℕ} (ht : t ≤ k) :
    |measureAt B ε θ v q x t - measureAt B ε θ v r y t| ≤
      (2*(gain (size (2*n) (memory n)):ℝ)^k*s)/(ε:ℝ) := by
  let D := ((B.apparatus ε θ).arm v).real
  have hh : D.Stochastic := h.legal.stochastic v
  have hs := Arm.propagate_le hh hd hq ht
  have hb := (Arm.iter_simplex hh q hx t).prefix_distance (Arm.iter_simplex hh r hy t)
    (D₀ (2*n) (memory n))
  have hu := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (gain_one (size (2*n) (memory n))) (n := k)) ((abs_nonneg _).trans hq)
  simp only [measureAt,Hardware.y,scan_eq,← sub_div,abs_div,abs_of_pos h.legal.eps_real,
    sub_sub_sub_comm _ q _ r]
  apply div_le_div_of_nonneg_right _ h.legal.eps_real.le
  refine (abs_sub _ _).trans ?_
  linarith

end Calendar
end Competing
