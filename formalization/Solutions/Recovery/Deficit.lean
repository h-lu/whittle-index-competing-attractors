module
public import Solutions.Recovery.Ration

/-! A quadratic drift argument for the frequency under pathwise rationing.
At a refusal the shifted deficit is nonpositive, so the linear term in
the drift estimate vanishes even though the selector has changed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
open scoped Classical
namespace Competing
open Support
namespace ration
variable {d : ℕ} {D : Arm d} {b : Budget} {ι : Initial d b} {δ α : ℝ}
  {f : Pop d b → Move b} {g : Pop d b → ℝ}

def deficit (g : Pop d b → ℝ) (α : ℝ) (p : Past d b) (x : Pop d b) :=
  p.length * α - dates p - g x - (1 + ‖g‖)

def penalty (g : Pop d b → ℝ) (α : ℝ) (p : Past d b) (x : Pop d b) :=
  max (deficit g α p x) 0 ^ 2

def width (g : Pop d b → ℝ) := 1 + 2 * ‖g‖

theorem bound (g : Pop d b → ℝ) (x) : -‖g‖ ≤ g x ∧ g x ≤ ‖g‖ :=
  abs_le.mp (by simpa using norm_le_pi_norm g x)

theorem refused (ha : α ≤ δ) (p : Past d b) (x : Pop d b)
    (he : ¬ dates p + 1 ≤ ⌊((p.length:ℝ)+1) * δ⌋₊) (hδ : 0 ≤ δ) :
    max (deficit g α p x) 0 = 0 := by
  apply max_eq_right
  have ht : ⌊((p.length:ℝ)+1) * δ⌋₊ ≤ dates p := by omega
  have hh := Nat.lt_floor_add_one (((p.length:ℝ)+1) * δ)
  unfold deficit
  linarith [(Nat.cast_le (α := ℝ)).mpr ht, (bound g x).1,
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p.length)]

theorem sq_step {u z k : ℝ} (h : |z| ≤ k) :
    max (u+z) 0 ^ 2 ≤ max u 0 ^ 2 + (2*max u 0)*z + k^2 := by
  have hh := sq_le_sq.mpr (h.trans (le_abs_self _))
  rcases le_total (u+z) 0 with hn|hn
  · rw [max_eq_right hn]
    nlinarith [sq_nonneg (max u 0 + z)]
  rw [max_eq_left hn]
  have hb := add_le_add_left (le_max_left u 0) z
  nlinarith [pow_le_pow_left₀ hn hb 2]

theorem increment (ha : α ∈ Set.Icc (0:ℝ) 1) (p : Past d b)
    (x : Pop d b) (a : Move b) (y : Pop d b) :
    penalty g α ((x,a)::p) y ≤ penalty g α p x + width g ^ 2 +
      (2*max (deficit g α p x) 0) * (α - changed x a + g x - g y) := by
  have hd : deficit g α ((x,a)::p) y =
      deficit g α p x + (α - changed x a + g x - g y) := by
    rw [deficit,deficit,dates_succ,List.length_cons,Nat.cast_succ]
    ring
  have hh : |α - changed x a + g x - g y| ≤ width g := by
    unfold changed width
    split <;> rw [abs_le] <;> constructor <;> linarith [ha.1,ha.2,bound g x,bound g y]
  rw [penalty,hd,penalty,add_right_comm]
  exact sq_step hh

theorem drift (hD : D.Stochastic) (hδ : 0 ≤ δ) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (ha' : α ≤ δ)
    (hf : ∀ x, α + g x ≤ changed x (f x) + ∑ y, D.step x (f x) y * g y)
    (p : Past d b) (x : Pop d b) (a : Move b) (hs : a ∈ (ration δ f p x).support) :
    ∑ y, D.step x a y * penalty g α ((x,a)::p) y ≤ penalty g α p x + width g ^ 2 := by
  let r := 2*max (deficit g α p x) 0
  let c := penalty g α p x + width g ^ 2
  have he : r * (α - changed x a + g x - ∑ y, D.step x a y * g y) ≤ 0 := by
    unfold ration at hs
    split at hs
    · have hh : a = f x := by simpa using hs
      subst a
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (le_max_right ..)) (by linarith [hf x])
    next h => simp [r,refused (g := g) ha' p x h hδ]
  refine (sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left (increment (g := g) ha p x a y) (Arm.step_nonneg hD x a y)).trans ?_
  change ∑ y, D.step x a y * (c + r * (α - changed x a + g x - g y)) ≤ c
  simp only [mul_add,sum_add_distrib,Arm.step_const hD]
  simp_rw [mul_left_comm (D.step x a _) r,← mul_sum,mul_sub,sum_sub_distrib,Arm.step_const hD]
  exact add_le_of_nonpos_right he

theorem cumulative (hD : D.Stochastic) (hδ : 0 ≤ δ) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (ha' : α ≤ δ) (hf : ∀ x, α + g x ≤ changed x (f x) + ∑ y, D.step x (f x) y * g y)
    (ι : Initial d b) (n : ℕ) :
    D.expect (ration δ f) ι n (penalty g α) ≤ n * width g ^ 2 := by
  induction n with
  | zero =>
    have h (x) : penalty g α [] x = 0 := by
      have hh : deficit g α [] x ≤ 0 := by
        simp only [deficit,List.length_nil,dates,List.filter_nil,Nat.cast_zero]
        linarith [(bound g x).1]
      simp [penalty,max_eq_right hh]
    simp [Arm.expect,Arm.run,h]
  | succ n ih =>
    rw [Arm.expect_succ,Nat.cast_succ,add_mul,one_mul]
    refine (Arm.expect_mono hD (ration δ f) ι n
      (g' := fun p x => penalty g α p x + width g ^ 2)
      (fun p x => pmf_le _ (drift hD hδ ha ha' hf p x))).trans ?_
    rw [Arm.expect_add,Arm.expect_const hD]
    exact add_le_add ih le_rfl

end ration
end Competing
