module
public import Solutions.Accumulator.Suppress
public import Solutions.Accumulator.Intermediate

/-! After the twenty readiness delays, all noninput groups have exactly the locked readings. Only the passive input is approximate. -/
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

namespace Decision
variable (h : Decision U w δ β y T a b η m true)
include h

theorem post (hk : 6000 ≤ k) (hu : k < b) : step U ((A) k) 0 ((Zₗ) (k+1)) η :=
  h.preclip hk hu ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans (h.persists hk hu.le).2.2.2)
    ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans
      (h.persists (by omega : 6000 ≤ k+1) hu).2.2.2)

theorem holds (hk : m+3 ≤ k) (hu : k ≤ b) : U.Holds ((A) k) :=
  (h.persists (by have := h.ready;omega : 6000 ≤ k) hu).2.1 hk

theorem ready_lock (j : Fin 20) (hk : m+4+j.val ≤ k) (hu : k ≤ b) :
    Group U ((A) k) (Gate.ready j) 1 := by
  have hh := h.ready
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    apply (h.post (by omega : 6000 ≤ k) hu).delay_on h.err
    rw [Logic.Table.earlier];split
    · exact guard_power (h.holds (by omega) (by omega))
    exact ih _ (by simp;omega) (by omega)

theorem outside_lock (hk : startBy δ ≤ k) (hu : k ≤ b) :
    Group U ((A) k) outside 1 := by
  have ht : Bright nn y (k*L) := by
    apply heated
    intro j hj hj'
    have ha : 6001+wait δ ≤ j := by unfold startBy at hk;omega
    exact (h.persists (by omega : 6000 ≤ j) (hj.trans hu)).2.2.1 ha
  exact fun _ hi => h.course.outside_one (length_of (by unfold startBy at hk;omega : 4000 ≤ k))
    (prior_bound hu h.horizon) (mod_pair _ _) ht hi

open Logic.Table

theorem fixed_group (hk : m+23 ≤ k) (hs : startBy δ ≤ k) (hu : k ≤ b) (hg : g ≠ input) :
    Group U ((A) k) g (if lit g then 1 else 0) := by
  have hh := h.ready
  have hc := h.holds (by omega : m+3 ≤ k) hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have ht := h.post (by omega : 6000 ≤ k) hu
  have hp := h.holds (by omega : m+3 ≤ k) (by omega)
  by_cases hl : lit g = true
  · rw [ite_eq_left hl]
    by_cases hi : highGuard g
    · exact fun i hi' => hc.1 i (by rw [hi'];exact hi)
    cases g
    case outside => exact h.outside_lock hs hu
    case clock => exact ht.saturate h.err (legal _) h.gains hp
    case ready j => exact h.ready_lock j (by omega) hu
    case latch c => cases c <;> simp [lit,highGuard] at hi hl
    all_goals simp [lit,highGuard] at hi hl
  rw [ite_eq_right hl]
  by_cases hu' : lowGuard g
  · exact fun i hi => hc.2 i (by rw [hi];exact hu')
  exact ht.suppressed h.err (legal _) hp ⟨hg,by rintro rfl;exact hl rfl⟩
    (Bool.eq_false_iff.mpr hl) hu'

theorem final_copy (hk : m+23 ≤ k) (hs : startBy δ ≤ k) (hu : k ≤ b) (i) :
    |(A) k i - (C).clone ((C).locked lit (β/w)) i| ≤ η := by
  have hh := h.ready
  rw [Circuit.clone]
  by_cases hi : (C).group i = input
  · rw [show (C).group i = (C).inp from hi,Circuit.locked_input]
    have ht := prior_bound hu h.horizon
    have hv := (h.persists (by omega : 6000 ≤ k) hu).2.2.2
    have hw := h.course.input_pre h.single (by omega : 4000 ≤ k) ht
      (h.course.hot (by omega) ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hv)) hi
    have he := h.errors k (by omega) hu i
    have hl := clip_error (show |(Zₗ) k i - (1/2-β/w)| ≤ η by
      rw [hw,add_sub_cancel_left];linarith [h.pos])
    rw [read_of_mem h.course.input_mem] at hl
    exact hl
  rw [Circuit.locked_const _ _ (show (C).group i ≠ (C).inp from hi),
    h.fixed_group hk hs hu hi i rfl,sub_self,abs_zero]
  exact h.pos.le

end Decision

end Relay
end Calendar
end Competing
