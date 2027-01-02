module
public import Solutions.Relay.Feedback

/-! A deterministic no-decision interval from the clock upper bound, including the first fractional readiness date. -/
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

local notation "readings" => Calendar.read ∘ z
local notation "R" => (U.R:ℝ)
local notation "J" => (U.S:ℝ)

theorem Ceiling.off (h : Ceiling U p z d x η) (hl : Group U p (latch d) 0)
    (hx : x+21*η ≤ 0) : Group U readings (latch d) 0 := by
  intro i hi
  have hh := h i hi
  rw [hl.zero] at hh
  exact read_zero (by linarith : z i ≤ 0)

namespace Prefix
variable (f : Prefix U w δ β y T a b η m)
include f

theorem blocked (hk : a+2 ≤ k) (hu : k ≤ m)
    (he : η*(2*R)^k ≤ 1/100) (d : Bool) :
    request U ((A) k) d + 21*η ≤ 0 := by
  have ha := f.early
  have hr := f.gains.rate
  have hd : η*R^k ≤ decay k/100 := by
    rw [mul_pow] at he
    have hh := mul_le_mul_of_nonneg_right he (decay_pos k).le
    rw [show η*(2^k*R^k)*decay k = 2^k*decay k*(η*R^k) by ring,decay_cancel] at hh
    linarith
  have hh := (f.weight_lower hk hu).mean
  have hc := (f.clock_upper (by omega : 6000 ≤ k) hu).mean
  apply le_trans (add_le_add_left (min_le_left ..) _)
  unfold balance
  linarith [le_mul_of_one_le_right f.pos.le (one_le_pow₀ (n := k) (by linarith : 1 ≤ R)),f.pos]

theorem shut (hn : η*(2*R)^n ≤ 1/100) (hk : 6000 ≤ k) (hu : k ≤ m)
    (ht : k ≤ n+4) (d : Bool) : Group U ((A) k) (latch d) 0 := by
  have ha := f.early
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k (a+20) with hh|hh
    · exact f.zero d hk hu hh
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ k)
    have hc := f.ceiling (by omega : a < l) (by omega)
      (f.run (by omega) (by omega)) (f.run (by omega) hu) d
    refine hc.off (ih _ (by omega) (by omega) (by omega) (by omega)) (f.blocked (by omega) (by omega) ?_ d)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [f.gains.rate] : 1 ≤ 2*R) (by omega : l ≤ n)) f.pos.le) hn

end Prefix

theorem Race.closed (f : Race U w δ β y T a b η)
    (hn : η*(2*R)^n ≤ 1/100) (hm : m ≤ b) (ht : m ≤ n+5) : Prefix U w δ β y T a b η m := by
  refine ⟨f,?_,hm⟩
  induction m with
  | zero => intro k hk hu;omega
  | succ j ih =>
    have hl := ih (by omega) (by omega)
    have hh : Prefix U w δ β y T a b η j := ⟨f,hl,by omega⟩
    intro k hk hu d
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hv|rfl
    · exact hl _ hk hv d
    have hw := (hh.shut hn hk le_rfl (by omega) d).avg
    dsimp only at hw ⊢;rw [hw];norm_num

end Relay
end Calendar
end Competing
