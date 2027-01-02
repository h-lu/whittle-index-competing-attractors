module
public import Solutions.Relay.Estimates

/-! Upper feedback bound and amplification of one prescribed clock pulse under a geometrically weighted one-sided error envelope. -/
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

local notation "R" => (U.R:ℝ)

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem clock_upper (hk : 6000 ≤ k) (hu : k ≤ m) :
    Below U ((A) k) clock (η*R^k - η) := by
  have hr := f.gains.rate
  have hr' : 1 ≤ R := by linarith
  have hh (l : ℕ) : 0 ≤ η*R^l - η :=
    sub_nonneg.mpr (le_mul_of_one_le_right f.pos.le (one_le_pow₀ hr'))
  induction k, hk using Nat.le_induction with
  | base =>
    intro i hi
    dsimp only
    rw [f.began i (by simp [hi])]
    exact hh _
  | succ k hk ih =>
    intro i hi
    have ht := (f.run hk hu).eqn hi (by simp [internal])
    rw [Logic.Table.eqn,(f.unmuted hk (by omega)).silent.zero] at ht
    have hp := (Logic.Table.fed_unit (legal (U := U) (w := w) (δ := δ) (y := y) k) i power).2
    have hc := (ih (by omega)).send (legal _) (by simp) i
    apply high_read (t := (Zₗ) (k+1) i) (hh _)
    rw [pow_succ]
    linarith only [(abs_le.mp ht).2,
      mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4*R+10) (sub_nonpos.mpr hp),
      mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_right hr f.pos.le,f.pos]

theorem clock_eq (hk : a < k) (hu : k < m) (hi : (C).group i = clock) :
    |(Zₗ) (k+1) i - R*U.inputRow ((A) k) i clock| ≤ η := by
  have he := f.early
  have ht := (f.run (by omega : 6000 ≤ k) hu).eqn hi (by simp [internal])
  rw [Logic.Table.eqn,(f.power_on hk hu.le).fed (by simp),
    (f.unmuted (by omega) hu.le).silent.zero,sub_self,mul_zero,mul_zero,add_zero,add_zero] at ht
  exact ht

end Prefix

structure Pulse (U : Logic.Table I) (w δ : ℚ) (y : ℕ → ℝ) (j b : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  first : Above U (rows ((U.circuit.layout.board w δ).gates y) (j*period U.circuit.n)) clock x
  later : ∀ k, j ≤ k → k < b → ∀ i, U.circuit.group i = clock →
    (U.R:ℝ) * U.inputRow (rows ((U.circuit.layout.board w δ).gates y) (k*period U.circuit.n)) i clock -
      x*2^(k+1-j) ≤ pre U w δ y ((k+1)*period U.circuit.n) i

namespace Prefix
variable (f : Prefix U w δ β y T a b η m) (hp : Pulse U w δ y j m x)
include f hp

theorem amplify (hj : a < j) (hk : j ≤ k) (hu : k ≤ m) :
    Above U ((A) k) clock (min 1 (x/2*R^(k-j) + x/2*2^(k-j))) := by
  have hr := f.gains.rate
  have hh := f.early
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,pow_zero,mul_one,add_halves]
    exact hp.first.mono (min_le_right ..)
  | succ k hk ih =>
    intro i hi
    have hc := (ih (by omega)).send (legal _) (by simp) i
    apply low_read (t := (Zₗ) (k+1) i) (min_le_left ..)
    rw [min_le_iff] at hc
    rcases hc with hc|hc
    · apply (min_le_left ..).trans
      have ht := f.clock_eq (by omega : a < k) hu hi
      nlinarith only [hr,hc,(abs_le.mp ht).1,f.small]
    refine (min_le_right ..).trans ?_
    have hv := hp.later k hk hu i hi
    simp only [show k+1-j = k-j+1 by omega,pow_succ] at hv ⊢
    linarith only [hv,mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_right hr (mul_nonneg hp.pos.le (by positivity : (0:ℝ) ≤ 2^(k-j))),
      mul_nonneg hp.pos.le (by positivity : (0:ℝ) ≤ 2^(k-j))]

end Prefix

end Relay
end Calendar
end Competing
