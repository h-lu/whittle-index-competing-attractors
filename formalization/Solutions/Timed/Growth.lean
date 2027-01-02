module
public import Solutions.Timed.View

/-! Growth estimates with explicit exponents. The stretched output
dominates the preparation of the next stage. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

theorem pow_mono {i j : ℕ} (h : i ≤ j) : (2:ℕ)^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem reps_mono : Monotone repetitions := fun _ _ h =>
  pow_mono (Nat.pow_le_pow_left h _)

theorem weight_le (s) : weight s ≤ 2^(4*s+2) := by
  have h₁ : s-1+1 ≤ 2^s := by have := Nat.lt_two_pow_self (n := s);omega
  have h₂ : 8^(s-1) ≤ 2^(3*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) (by omega)
  have h₃ := h₁.trans (pow_mono (show s ≤ 3*s by omega))
  have h₄ : factor s ≤ 2^(3*s+2) := by
    rw [pow_add]
    have := (factor_bounds s).2
    omega
  have h₅ : s ≤ 2^s := Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul h₅ h₄).trans
  rw [← pow_add]
  exact pow_mono (by omega)

theorem period_le (s) : period s ≤ 2^(5*s+3) := by
  have h : s+2 ≤ 2^(s+1) := Nat.lt_two_pow_self
  apply (Nat.mul_le_mul h (weight_le s)).trans
  rw [← pow_add]
  exact pow_mono (by omega)

theorem period_ge (s) : 8^s ≤ period (s+1) := by
  have h := Nat.le_mul_of_pos_left (factor (s+1)) (Nat.succ_pos s)
  exact ((factor_bounds (s+1)).1.trans h).trans
    (Nat.le_mul_of_pos_left (weight (s+1)) (by omega))

theorem weight_ge (s) : s ≤ weight s := Nat.le_mul_of_pos_right _ (factor_pos s)

theorem period_size (s) : s ≤ period s :=
  (weight_ge s).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem overhead_le (s) : Timer.overhead s ≤ 3*repetitions s := by
  have ht : s^2 ≤ repetitions s := Nat.lt_two_pow_self.le
  unfold Timer.overhead;omega

theorem duration_le (s) : duration s ≤ 2^(s^2+5*s+4) := by
  have ht : 3 ≤ 2^(5*s+3) := le_trans (show 3 ≤ 2^2 by decide) (pow_mono (by omega))
  rw [duration,add_assoc,pow_add]
  change _ ≤ repetitions s * _
  rw [show 5*s+4 = 5*s+3+1 by omega,pow_succ]
  have hl := overhead_le s
  have hu := Nat.mul_le_mul_left (repetitions s) (period_le s)
  nlinarith

theorem onset_upper (s) : onset s ≤ 2^(s^2+5*s+5) := by
  induction s with
  | zero => simp [onset]
  | succ s ih =>
    have h : duration s ≤ 2^(s^2+5*s+5) := (duration_le s).trans (pow_mono (by omega))
    rw [onset]
    refine le_trans ?_ (pow_mono (show s^2+5*s+5+1 ≤ (s+1)^2+5*(s+1)+5 by nlinarith))
    rw [pow_succ]
    split <;> omega

theorem onset_le (s) : onset s ≤ repetitions (s+3) :=
  (onset_upper s).trans (pow_mono (by nlinarith))

theorem onset_lower (hs : 0 < s) : repetitions s * period s ≤ onset (s+1) := by
  rw [onset_succ hs,duration];omega

theorem overhead_small (A : ℕ) : ∀ᶠ s in atTop, A * Timer.overhead s ≤ onset s := by
  filter_upwards [eventually_ge_atTop (48*A+2)] with s hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ s)
  apply le_trans (Nat.mul_le_mul_left A (overhead_le _))
  refine le_trans ?_ (onset_lower (show 0 < u+1 by omega))
  apply le_trans _ (Nat.mul_le_mul_left _ (period_ge u))
  have ha : A*3*8 ≤ 2^u := by have := Nat.lt_two_pow_self (n := u);omega
  have he : repetitions (u+2) = repetitions (u+1) * 2^(2*u) * 8 := by
    unfold repetitions
    rw [← pow_add,show (8:ℕ) = 2^3 by decide,← pow_add]
    ring_nf
  rw [he,show (8:ℕ)^u = 2^(2*u)*2^u by
    rw [← pow_add,show 2*u+u = 3*u by omega,pow_mul];rfl]
  linarith [Nat.mul_le_mul_left (repetitions (u+1)*2^(2*u)) ha]

end Competing.Calendar.Machine.Timed
