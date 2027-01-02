module
public import Solutions.Calendar.Signals

/-! Absolute message budget and stability of the actual readings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
namespace Competing.Calendar
variable {n : ℕ}

def star (n : ℕ) := (n:ℚ) * (reserves n) / 2

theorem star_nonneg (n : ℕ) : 0 ≤ star n := by unfold star;positivity

theorem lipschitz (a b c d : ℝ) :
    |clip a b - clip c d| ≤ max |a-c| |b-d| := by
  unfold clip
  refine (abs_min_sub_min_le_max ..).trans (max_le_max le_rfl ?_)
  simpa using abs_max_sub_max_le_max b 0 d 0

theorem read_lip (a b : ℝ) : |read a-read b| ≤ |a-b| := by
  simpa [read] using lipschitz 1 a 1 b

theorem read_mono : Monotone read := fun _ _ h => min_le_min le_rfl (max_le_max h le_rfl)

theorem saturated (v : ℝ) : v < 1/5 → g₂ v = 0 := fun h => read_zero (by linarith)
theorem plateau (v : ℝ) : 1/5 ≤ v → g₁ v = 1 := fun h => read_one (by linarith)

namespace Board
variable (B : Board n)

def variation (s : Pos n → ℝ) (j) :=
  ∑ i ∈ Icc (gate j) (d0 (2*n)), |s i-B.w i|

theorem cut_lip (s : Pos n → ℝ) (j y) :
    |clip (s (gate j)) (y-tail s (gate j)) -
      clip (B.w (gate j)) (y-tail B.w (gate j))| ≤ B.variation s j := by
  apply (lipschitz ..).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm (tail B.w _),tail,tail,← sum_sub_distrib]
  refine max_le (single_le_sum (f := fun i => |s i - B.w i|) (fun _ _ => abs_nonneg _)
    (mem_Icc.mpr ⟨le_rfl,(gate_lt j).le⟩)) ((abs_sum_le_sum_abs _ _).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg Ioc_subset_Icc_self fun _ _ _ => abs_nonneg _

variable {B}
namespace Valid
variable (h : B.Valid)
include h

theorem reading_bound (s : Pos n → ℝ) (j y) :
    B.lam * |B.x s j y - B.z j y| ≤ B.variation s j := by
  rw [← abs_of_pos h.lam,← abs_mul,mul_sub,h.measured,h.weighted]
  exact B.cut_lip s j y

theorem sum_slopes : ∑ i, ∑ k, |(B.W.slope i k:ℝ)| ≤ (star n:ℝ) := by
  have h1 (i) : ∑ k, |B.W.slope i k| ≤ (reserves n:ℚ)/2 := by
    linarith [B.W.budget i,h.wire.amount_le i]
  have ht := sum_le_sum (s := univ) fun i _ => h1 i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc] at ht
  unfold star
  exact_mod_cast ht

theorem messages (y : Step n → ℝ) :
    ∑ k, |B.ψ k (y k)| ≤ star n * (B.lam:ℝ) := by
  simp only [ψ]
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sum_slopes h.lam.le)
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_mul,abs_of_pos h.lam,z,abs_of_nonneg (read_le _).1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.lam.le (read_le _).2) (abs_nonneg _)

theorem messages_sum (y : Step n → ℝ) :
    |∑ k, B.ψ k (y k)| ≤ star n * (B.lam:ℝ) :=
  (abs_sum_le_sum_abs _ _).trans (h.messages y)

omit h in
theorem passive_zero (y) : ∑ k, B.ψ k y = 0 := by
  simp only [ψ]
  rw [sum_comm]
  simp [← mul_sum,← Rat.cast_sum,B.W.zero]

theorem start_pos (j) : 8 ≤ (B.start j:ℝ) := by
  have h0 := h.widths
  have ht : B.w (d0 (2*n)) ≥ 8 := by
    rw [w,B.width₀];exact_mod_cast h.enough
  rw [← show tail B.w (gate j) = B.start j from B.tail_gate _]
  exact ht.trans (single_le_sum (f := B.w)
    (fun i _ => Rat.cast_nonneg.mpr (h0 i).le) (mem_Ioc.mpr ⟨gate_lt j,le_rfl⟩))

theorem quiet {y : ℝ} (hy : y ≤ 8) (k) : B.ψ k y = 0 := by
  have hz (i) : B.z i y = 0 :=
    read_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.trans (h.start_pos i))) h.lam.le)
  simp [ψ,hz]

end Valid
end Board
end Competing.Calendar
