module
public import Solutions.Relay.Commit

/-! A negative choice drains the marker. A positive choice establishes the coupled lock, which then persists until the horizon. -/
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

theorem positive (hk : m+1 ≤ k) (hu : k ≤ m+6) :
    Group U ((A) k) (latch true) 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact h.commit
  | succ k hk ih =>
    exact (h.next (by omega) hu).commit h.err h.gains (legal _)
      (by rw [(ih (by omega)).avg];norm_num) (Or.inl rfl)

theorem mute_on (hk : m+2 ≤ k) (hu : k ≤ m+6) : Group U ((A) k) mute 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (h.next (by omega) hu).suppress h.err (h.positive (by omega) (by omega))

theorem no_alarm (hk : m ≤ k) (hu : k ≤ m+3) :
    Group U ((A) k) alarm 0 ∧ Group U ((A) k) fire 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hh := h.unmuted h.ready le_rfl
    exact ⟨hh.alarm,hh.fire⟩
  | succ k hk ih =>
    have ht := h.next hk (by omega)
    have hh := (ih (by omega)).1
    exact ⟨ht.disarmed h.err hh (h.alive hk (by omega)).2
      ((h.faint _ hk (by omega)).mean.trans (by norm_num : (1:ℝ)/20 ≤ 1/10)),
      ht.quiet h.err hh⟩

theorem lock : U.Holds ((A) (m+3)) := by
  have hh := h.no_alarm (by omega : m ≤ m+3) le_rfl
  have ha := h.alive (by omega : m ≤ m+3) (by omega)
  exact locked ha.1 (h.mute_on (by omega) (by omega)) (h.positive (by omega) (by omega))
    hh.1 hh.2 ha.2 ((h.next (by omega : m ≤ m+2) (by omega)).muted h.err h.gains (legal _)
      (h.mute_on le_rfl (by omega)))

theorem persists (hk : 6000 ≤ k) (hu : k ≤ b) :
    (A) k (C).output = 0 ∧ (m+3 ≤ k → U.Holds ((A) k)) ∧
    (6001+wait δ ≤ k → (ℳ) k = 1) ∧ 3/5 ≤ (ℳ) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hb := prior_bound hu h.horizon
    have hy (j) (hj : 6000 ≤ j) (hj' : j < k) := ih j hj' hj (hj'.le.trans hu)
    have hv := h.course.rise h.seed hk (by omega) (fun _ hi hi' => (hy _ hi hi').1)
    suffices (A) k (C).output = 0 ∧ (m+3 ≤ k → U.Holds ((A) k)) from ⟨this.1,this.2,hv.2,hv.1⟩
    rcases lt_or_ge k (m+3) with hl|hl
    · refine ⟨?_,by omega⟩
      rcases le_total k m with ht|ht
      · exact (h.unmuted hk ht).fire.out
      exact (h.no_alarm ht hl.le).2.out
    suffices U.Holds ((A) k) from ⟨(guard_fire this).out,fun _ => this⟩
    have hm := h.ready
    rcases hl.eq_or_lt with rfl|hl
    · exact h.lock
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hh := hy k (by omega) (by omega)
    have ht := h.preclip (by omega : 6000 ≤ k) hu ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hh.2.2.2)
      ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hv.1)
    exact ht.preserve h.err (legal _) h.gains (hh.2.1 (by omega))
      (by rw [(show Group U 0 power 0 from fun _ _ => rfl).avg];norm_num)

end Decision

theorem Decision.negative (h : Decision U w δ β y T a b η m false)
    (hk : m+2*wait δ+5 ≤ k) (hu : k ≤ b) : (ℳ) k = 0 := by
  have hm := h.ready
  have hh : Group U ((A) (m+2)) alarm 1 :=
    (h.next (by omega : m ≤ m+1) (by omega)).ring h.err (legal _) (Or.inr (Or.inl h.commit))
  have ht := h.next (by omega : m ≤ m+2) (by omega)
  exact h.course.clear (by omega : 4000 ≤ m+3) h.horizon
    (ht.ring h.err (legal _) (Or.inl hh)) (ht.firing h.err hh) (by omega) hu

end Relay
end Calendar
end Competing
