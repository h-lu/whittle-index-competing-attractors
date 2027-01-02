module
public import Solutions.Relay.Race

/-! Propagation through each of the twenty readiness delays, with the first fractional row left free. -/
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

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem delayed (j : Fin 20) (hk : 6000 ≤ k) (hu : k ≤ m) (ha : k ≤ a+j.val) :
    Group U ((A) k) (ready j) 0 := by
  have he := f.early
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (k+1) a with hl|hl
    · exact (f.first.rest _ hk hl).delay j
    have hd : j.val ≠ 0 := by omega
    apply (f.run (by omega : 6000 ≤ k) hu).delay_off f.err
    rw [Logic.Table.earlier,ite_eq_right hd]
    exact ih _ (by omega) (by omega) (by simp;omega)

theorem ready_on (j : Fin 20) (hk : a+j.val+2 ≤ k) (hu : k ≤ m) :
    Group U ((A) k) (ready j) 1 := by
  have he := f.early
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    apply (f.run (by omega : 6000 ≤ k) hu).delay_on f.err
    rw [Logic.Table.earlier]; split
    · exact f.power_on (by omega) (by omega)
    exact ih _ (by simp;omega) (by omega)

theorem zero (d : Bool) (hk : 6000 ≤ k) (hu : k ≤ m) (ha : k ≤ a+20) :
    Group U ((A) k) (latch d) 0 := by
  have he := f.early
  induction k with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (k+1) a with hl|hl
    · exact (f.first.rest _ hk hl).low d
    exact (f.run (by omega : 6000 ≤ k) hu).lock_off f.gains f.err (legal k)
      (f.delayed 19 (by omega) (by omega) (by change k ≤ a+19;omega)) (ih (by omega) (by omega) (by omega))

theorem loaded (hk : a+2 ≤ k) (hu : k ≤ m) (hi : (C).group i = tape) :
    |(A) k i - Calendar.read (β/w)| ≤ 2*η := by
  have he := f.early
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hw := f.input_bound (by omega : 6000 ≤ k) (by omega)
  have ht := (f.run (by omega : 6000 ≤ k) hu).eqn hi (by simp [internal])
  rw [Logic.Table.eqn,(f.power_on (by omega : a < k) (by omega)).fed (by simp),
    (f.unmuted (by omega : 6000 ≤ k) (by omega)).silent.zero,feq _ (by simp [hi])] at ht
  refine (read_lip ((Zₗ) (k+1) i) _).trans ?_
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hw).1,(abs_le.mp hw).2,f.pos]

end Prefix

end Relay
end Calendar
end Competing
