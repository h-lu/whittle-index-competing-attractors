module
public import Solutions.Fixed.Prepared

/-! The computer is fixed before the gains. Use an explicit upper
bound on all row sums, independent of the marker and the latches. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory
namespace Calendar
variable {n t : ℕ} {P : Layout n} {w κ δ ε : ℚ} {β q : ℝ}

namespace Logic.Program
variable {Y : Type} [Fintype Y] (P : Program Y)

def sensitivity := 100 + 2 * ∑ i, P.damp i

theorem damp_pos (i) : 0 < P.damp i := by
  unfold damp total
  positivity

theorem damp_bound (i) : 2*P.damp i + 100 ≤ P.sensitivity := by
  unfold sensitivity
  linarith [single_le_sum (f := P.damp) (fun j _ => (P.damp_pos j).le) (mem_univ i)]

theorem large : (100:ℚ) ≤ P.sensitivity := by
  unfold sensitivity;linarith [sum_nonneg (s := univ) (fun i _ => (P.damp_pos i).le)]

theorem scale_lip (i) {d e t u g : ℝ} {x y : Y → ℝ}
    (hd : |d-e| ≤ g) (ht : |t-u| ≤ g) (hx : ∀ j, |x j - y j| ≤ g) :
    |Calendar.read (P.step 1 d t 0 x i) - Calendar.read (P.step 1 e u 0 y i)| ≤ (P.sensitivity:ℝ)*g := by
  have h₀ := (abs_nonneg _).trans hd
  have h₁ (a : ℚ) {r s : ℝ} (h : |r-s| ≤ g) : |(a:ℝ)*r-a*s| ≤ (|a|:ℚ)*g := by
    rw [← mul_sub,abs_mul,Rat.cast_abs];gcongr
  have h₂ : |(∑ j, (P.term i j:ℝ)*x j) - ∑ j, (P.term i j:ℝ)*y j| ≤ (P.total i:ℝ)*g := by
    rw [← sum_sub_distrib,total,Rat.cast_sum,sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => h₁ _ (hx j))
  have h₃ : (P.total i:ℝ) + ↑|P.read i| + ↑|P.event i| ≤ P.sensitivity := by
    rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le]
    have he := P.damp_bound i
    have hv := P.damp_pos i
    unfold damp at *
    linarith [abs_nonneg (P.power i)]
  refine (read_lip ..).trans ?_
  simp only [step,line,mul_zero,sub_zero,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,
    add_sub_add_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ h₀)
  rw [add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₂ (h₁ _ ht))) (h₁ _ hd))

def exponent := 8 + ⌈(2*P.sensitivity+2)^8 + 100⌉₊

def table : Logic.Table Y := ⟨P,2^P.exponent,2^(2*P.exponent*(P.exponent+1))⟩

theorem at_least : 8 ≤ P.exponent := Nat.le_add_right ..

theorem strict : (2*P.sensitivity+2)^8 + 100 < P.table.R := by
  have hs : (P.exponent:ℚ) < 2^P.exponent := by exact_mod_cast Nat.lt_two_pow_self
  apply lt_of_le_of_lt _ hs
  rw [exponent,Nat.cast_add]
  linarith [Nat.le_ceil ((2*P.sensitivity+2)^8 + 100)]

theorem gains : P.table.Gains := by
  have hh : 9 ≤ 2*P.exponent*(P.exponent+1) := by nlinarith [P.at_least]
  exact ⟨le_trans (by norm_num : (256:ℚ) ≤ 2^8) (pow_le_pow_right₀ (by norm_num) P.at_least),
    le_trans (by norm_num : (512:ℚ) ≤ 2^9) (pow_le_pow_right₀ (by norm_num) hh)⟩

end Logic.Program
end Calendar
end Competing
