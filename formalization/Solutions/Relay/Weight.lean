module
public import Solutions.Relay.Estimates

/-! Two-sided feedback bounds on the shrinking weight. These allow an arbitrary value on the first fractional delay. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}

local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

local notation "M" => Circuit.avg C
local notation "X" => fun j : ℕ => rows G (j*L-H)
local notation "P" => fun j : ℕ => Circuit.avg C ((A) j) power

variable {m : ℕ} {d c : Bool} {e x : ℝ}
local notation "atG" => fun (j : ℕ) (d : Gate I) => Circuit.avg C ((A) j) d

def factor (δ : ℚ) := (2:ℝ)^(startBy δ + 6)
theorem factor_pos (δ) : 0 < factor δ := by unfold factor; positivity

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem weight_eq (hk : a < k) (hu : k < m) (hi : (C).group i = weight) :
    |(Zₗ) (k+1) i - (U.inputRow ((A) k) i weight/2 + 3*1 - 2*(M) ((A) k) (ready 3) - 1 - 20*0)| ≤ η := by
  have hh := f.early
  have ht := (f.run (by omega : 6000 ≤ k) hu).eqn hi (by simp [internal])
  rw [Logic.Table.eqn,(f.power_on hk hu.le).fed (by simp),
    (f.unmuted (by omega) hu.le).silent.zero,feq _ (g := ready 3) (by simp [hi])] at ht
  exact ht

theorem weight_one (hu : a+2 ≤ m) : Group U ((A) (a+2)) weight 1 := by
  intro i hi
  have hh := f.early
  have ht := (abs_le.mp (f.weight_eq (by omega : a < a+1) hu hi)).1
  have hd := f.delayed 3 (by omega : 6000 ≤ a+1) (by omega) (by change a+1 ≤ a+3;omega)
  rw [hd.avg] at ht
  have hl := (Logic.Table.fed_unit (legal (U := U) (w := w) (δ := δ) (y := y) (a+1)) i weight).1
  apply read_one (x := (Zₗ) (a+1+1) i)
  linarith [f.small]

theorem weight_lower (hk : a+2 ≤ k) (hu : k ≤ m) :
    Above U ((A) k) weight (decay k-2*η) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro i hi
    rw [f.weight_one hu i hi]
    linarith [decay_le (a+2),f.pos]
  | succ k hk ih =>
    intro i hi
    have hh := (ih (by omega)).send (legal _) (by simp) i
    have hd := (Logic.Table.mean_unit (legal (U := U) (w := w) (δ := δ) (y := y) k) (ready 3)).2
    have hw := (abs_le.mp (f.weight_eq (by omega : a < k) hu hi)).1
    apply low_read (t := (Zₗ) (k+1) i)
    · linarith [decay_le (k+1),f.pos]
    rw [decay_next]
    linarith

theorem weight_upper (hk : a+5 ≤ k) (hu : k ≤ m) :
    Below U ((A) k) weight (factor δ * decay k+2*η) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro i hi
    have he := f.late
    have hl : 2^(a+5) ≤ factor δ := by unfold factor;gcongr <;> [norm_num;omega]
    have hh := mul_le_mul_of_nonneg_right hl (decay_pos (a+5)).le
    rw [decay_cancel] at hh
    linarith [(legal (U := U) (w := w) (δ := δ) (y := y) (a+5) i).2,f.pos]
  | succ k hk ih =>
    intro i hi
    have hh := (ih (by omega)).send (legal _) (by simp) i
    have hd := f.ready_on 3 (by change a+3+2 ≤ k;omega) (by omega : k ≤ m)
    have hw := (abs_le.mp (f.weight_eq (by omega : a < k) hu hi)).2
    rw [hd.avg] at hw
    apply high_read (t := (Zₗ) (k+1) i)
    · have := f.pos;have := factor_pos δ;have := decay_pos (k+1);positivity
    rw [decay_next]
    linarith

end Prefix

end Relay
end Calendar
end Competing
