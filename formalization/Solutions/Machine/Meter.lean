module
public import Solutions.Machine.Service

/-! The integer meter agrees with the exact rational queue and
has a common size bound independent of the program number. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine


def offered (e n j : ℕ) := target (execute e n).output j
def meter (e : ℕ) : ℕ → Meter
  | 0 => ((0,1),0)
  | k+1 => update (k+1) (meter e k) (offered e (k+1) (meter e k).2)

theorem offered_eq (e n j) :
    (Tape.complete e n)[j]? = value (offered e n j) := target_eq _ _

theorem offered_bound (e n j) :
    (offered e n j).1 ≤ (offered e n j).2 ∧ (offered e n j).2 ≤ 2^n := by
  have hh := target_bound (execute e n).output j
  exact ⟨hh.1,hh.2.trans (Nat.pow_le_pow_right (by decide) (proper e n).length)⟩

theorem meter_pos (e n) : 0 < (meter e n).1.2 := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [meter,update]
    split
    · exact ih
    next h =>
      split_ifs
      · exact Nat.mul_pos ih (Nat.succ_pos _)
      · exact Nat.mul_pos ih (Nat.succ_pos _)
      exact Nat.pos_of_ne_zero h

theorem meter_eq (e n) : decoded (meter e n) = Tape.queue e n := by
  induction n with
  | zero => simp [meter,decoded,ratio,Tape.queue]
  | succ n ih =>
    rw [meter,update_eq (Nat.succ_pos n) (meter_pos _ _),Tape.queue,← ih,Tape.serve,offered_eq]
    rfl

theorem meter_index (e n) : (meter e n).2 ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [meter,update]
    split_ifs <;> first | exact Nat.le_succ_of_le ih | exact Nat.succ_le_succ ih

theorem meter_le (e n) : (meter e n).1.1 ≤ (meter e n).1.2 := by
  have hu : (Tape.queue e n).1 ≤ 1 := by
    cases n
    · simp [Tape.queue]
    next i => exact (Tape.queue_move _ i).2.2.2.2
  rw [← meter_eq] at hu
  change ((meter e n).1.1:ℚ)/(meter e n).1.2 ≤ 1 at hu
  have hv := meter_pos e n
  exact_mod_cast (div_le_one (by positivity)).mp hu

def work (s : ℕ) := (s+2)^s

theorem work_two (s) : 2^s ≤ work s := Nat.pow_le_pow_left (by omega) s
theorem work_step (s) : work s * (s+2) ≤ work (s+1) := by
  rw [work,work,← pow_succ]
  exact Nat.pow_le_pow_left (by omega) _

theorem work_mono : Monotone work := by
  refine monotone_nat_of_le_succ fun s => ?_
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (work_step s)

theorem meter_bound (e n) : (meter e n).1.2 ≤ work n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h₁ := ih.trans (work_mono (Nat.le_succ n))
    have h₂ := (Nat.mul_le_mul ih (Nat.le_succ (n+1))).trans (work_step n)
    rw [meter,update]
    split_ifs
    · exact h₁
    · exact h₂
    · exact h₂
    exact (offered_bound ..).2.trans (work_two _)

end Competing.Calendar.Machine
