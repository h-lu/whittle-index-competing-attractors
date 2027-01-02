module
public import Solutions.Relay.Contest

/-! During the initial lead the losing copies stay off. Once the margin is large enough, the two geometric bounds remain separated regardless of subsequent signs. -/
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

variable {o : ℕ}
local notation "Dₖ" => fun k => difference U ((A) k)
local notation "Eₖ" => fun k => balance U ((A) k)
local notation "V" => fun k d => request U ((A) k) d

namespace Contest
variable (h : Contest U w δ β y T a b η m n j l d x e)
include h

theorem lose (hk : n ≤ k) (hu : k+3 ≤ m) :
    Below U ((A) (k+3)) (latch (!d)) (ceilingVal J e (k-l)) := by
  have he := h.early
  have ht := h.time
  induction k, hk using Nat.le_induction with
  | base =>
    have hh := h.order.trans h.after.le
    intro i hi
    rw [h.shut h.closed (by omega) hu (by omega) _ i hi,ceilingVal,
      Nat.sub_eq_zero_of_le hh,pow_zero,mul_one,sub_self]
  | succ k hk ih =>
    have hw := (h.feedback (by omega : a+18 ≤ k) hu (!d)).upper
    rcases lt_or_ge k l with hl|hl
    · have hf := ih (by omega)
      rw [ceilingVal,Nat.sub_eq_zero_of_le hl.le,pow_zero,mul_one,sub_self] at hf
      have hh : Group U ((A) (k+3)) (latch (!d)) 0 :=
        fun i hi => le_antisymm (hf i hi) (legal _ i).1
      rw [ceilingVal,Nat.sub_eq_zero_of_le hl,pow_zero,mul_one,sub_self]
      exact fun i hi => (hw.off hh (h.oppose hk hl (by omega)) i hi).le
    rw [Nat.succ_sub hl]
    exact hw.grow h.gains (legal _) (ih (by omega)) (h.low_request hk (by omega) _) h.positive.le

theorem start_win (hk : j+1 ≤ k) (hl : k ≤ l) (hu : k+3 ≤ m) :
    Above U ((A) (k+3)) (latch d) (min 1 (x*J^(k-(j+1)))) := by
  have he := h.early
  have ht := h.time
  have ho := h.order
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,mul_one]
    have hf := h.feedback (by omega : a+18 ≤ j) hu d
    have hp : Above U ((A) (j+3)) (latch d) (min 1 0) :=
      fun i _ => (min_le_right ..).trans (legal _ i).1
    refine hf.bound h.gains (legal _) hp ?_ ?_ <;>
      linarith [h.gains.lock,h.support le_rfl hl (by omega),h.margin]
  | succ k hk ih =>
    rw [Nat.succ_sub hk]
    exact (h.feedback (by omega : a+18 ≤ k) hu d).raise h.gains (legal _)
      (ih (by omega) (by omega)) (h.support (by omega) hl (by omega)) h.margin.le

theorem win (hk : l ≤ k) (hu : k+3 ≤ m) :
    Above U ((A) (k+3)) (latch d) (floorVal J e (k-l)) := by
  have ht := h.time
  have ho := h.order.trans h.after.le
  induction k, hk using Nat.le_induction with
  | base =>
    apply (h.start_win h.after le_rfl hu).mono
    rw [floorVal,Nat.sub_self,pow_zero,mul_one]
    exact min_le_min le_rfl h.enough
  | succ k hk ih =>
    rw [Nat.succ_sub hk]
    exact (h.feedback (by omega : a+18 ≤ k) hu d).grow h.gains (legal _)
      (ih (by omega)) (h.buffer hk (by omega)) h.positive.le h.e_le

theorem by_time (hr : l ≤ r) (hp : 1 ≤ e*J^(r-l)) : m ≤ r+3 := by
  by_contra! hu
  have hl := (h.win hr hu.le).mean
  have hh := h.low (r+3)
    (by have := h.early;have := h.time;have := h.order;have := h.after;omega) hu d
  have he : 1 ≤ floorVal J e (r-l) := by
    apply le_min le_rfl
    have ht := one_le_pow₀ (n := 4) h.one
    have hv := le_mul_of_one_le_right (show 0 ≤ e*J^(r-l) by linarith) ht
    linarith [h.positive]
  exact (by norm_num : ¬ (1:ℝ) ≤ 1/20) (he.trans (hl.trans hh))

end Contest

end Relay
end Calendar
end Competing
