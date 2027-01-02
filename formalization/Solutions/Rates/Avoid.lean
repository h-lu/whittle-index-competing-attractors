module
public import Solutions.Rates.Occupancy

/-! Finite-time non-entry estimates, including the initial date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace Competing.FinChain
variable {X : Type*} [Fintype X] (Q : FinChain X) (S : X → Prop)

def avoid : ℕ → X → ℝ
  | 0, _ => 1
  | n+1, x => if S x then 0 else Q.T (avoid n) x

theorem avoid_nonneg (n : ℕ) : 0 ≤ Q.avoid S n := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih =>
    intro x
    rw [avoid]
    split
    · exact le_rfl
    exact ((map_zero Q.T).symm.le.trans (Q.mono ih)) x

theorem avoid_le (n : ℕ) : Q.avoid S n ≤ fun _ => 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro x
    rw [avoid]
    split
    · exact zero_le_one
    exact ((Q.mono ih).trans_eq (Q.const 1)) x

theorem avoid_transfer {m : ℕ} {c : ℝ} (h : Q.avoid S m ≤ fun _ => c) (n : ℕ) :
    Q.avoid S (m+n) ≤ c • Q.avoid S n := by
  induction n with
  | zero =>
    intro x
    simpa [avoid] using h x
  | succ n ih =>
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,avoid]
    split
    · simp
    simpa using Q.mono ih x

theorem avoid_mono : Antitone (Q.avoid S) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [add_comm k] using Q.avoid_transfer S (Q.avoid_le S k) m

theorem avoid_hit [DecidableEq X] {y : X} (hy : S y) (n : ℕ) (x : X) :
    Q.avoid S (n+1) x + Q.hit y n x ≤ 1 := by
  induction n generalizing x with
  | zero => simpa [hit] using Q.avoid_le S 1 x
  | succ n ih =>
    rw [avoid]
    split
    · simpa using Q.hit_le y (n+1) x
    let v := fun i => if i = y then 1 else Q.hit y n i
    have hv : Q.avoid S (n+1) + v ≤ fun _ => 1 := by
      intro i
      by_cases hi : i = y
      · simp [v,hi,avoid,hy]
      simpa [hi,v] using ih i
    have h := (Q.mono hv).trans_eq (Q.const 1)
    rw [map_add] at h
    exact h x

theorem avoid_blocks [DecidableEq X] {n : ℕ} {a : ℝ}
    (h : ∀ x, ∃ y, S y ∧ a ≤ Q.hit y n x) (k : ℕ) :
    Q.avoid S ((n+1)*k) ≤ fun _ => exp (-a*k) := by
  have ht : Q.avoid S (n+1) ≤ fun _ => exp (-a) := by
    intro x
    obtain ⟨y,hy,hx⟩ := h x
    linarith [Q.avoid_hit S hy n x,add_one_le_exp (-a)]
  induction k with
  | zero => intro x; simp [avoid]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    intro x
    refine (Q.avoid_transfer S ht _ x).trans ?_
    rw [Pi.smul_apply,smul_eq_mul,Nat.cast_succ,mul_add,mul_one,add_comm _ (-a),exp_add]
    exact mul_le_mul_of_nonneg_left (ih x) (exp_pos _).le

end Competing.FinChain
