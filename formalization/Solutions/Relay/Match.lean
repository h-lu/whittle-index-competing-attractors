module
public import Solutions.Relay.Guard
public import Solutions.Relay.Sound

/-! The older marker sees the challenger's preceding power. The challenger sees the older marker one more period back. -/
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

local notation "Y" => atTime y H
local notation "A₁" => fun j : ℕ => rows (Board.gates B Y) (j*L)
local notation "X₁" => fun j : ℕ => rows (Board.gates B Y) (j*L-H)
local notation "ℳ₁" => fun j : ℕ => Signal.activity Y (j*L)

theorem cross_back (j : ℕ) : (X) (j+1) = (A₁) j := by
  have he : (j+1)*L-H = H+j*L := by rw [Nat.succ_mul]; unfold period;omega
  funext i
  simp only [rows,Board.gates,atTime,he,add_assoc]

theorem cross_ahead (hj : 0 < j) : (X₁) j = (A) j := by
  have he : H ≤ j*L :=
    (by unfold period;omega : H ≤ L).trans (Nat.le_mul_of_pos_left _ hj)
  funext i
  simp only [rows,Board.gates,atTime,← add_assoc,Nat.add_sub_of_le he]

theorem elder {Z' : ℕ → ℝ} (h : Empirical.Rival U w δ (Signal.activity Z') Z' t)
    (hh : y = atTime Z' t) :
    Seed nn Y ∧ U.Holds ((A₁) 6000) := by
  subst y
  have hl (j : ℕ) (hj : j ≤ 6000) : t+(H+j*L) ≤ t+40*S := by
    have he := Nat.mul_le_mul_right (period nn) hj
    unfold span period at *;omega
  have he (j : ℕ) : t+(H+j*L) ≡ t+H [MOD L] := by rw [← add_assoc];simp
  constructor
  · intro j hj _
    exact (by norm_num : (3:ℝ)/5 ≤ 99/100).trans (h.lit _ (by omega) (hl j (by omega)) (he j))
  have hc := (h.hold _ (by omega) (hl 6000 le_rfl) (he _)).holds
  constructor
  · intro i hi
    simpa only [rows,Board.gates,atTime,add_assoc] using hc.1 i hi
  intro i hi
  simpa only [rows,Board.gates,atTime,add_assoc] using hc.2 i hi

namespace Course
variable (h : Course U w δ β (atTime y (half U.circuit.n)) T)
include h

theorem before (hs : Seed nn Y) (hr : U.Holds ((A₁) 6000))
    (hf : First U w δ y a) (hk : 6000 ≤ k) (hu : k ≤ a) (hb : k*L+H ≤ T) :
    U.Holds ((A₁) k) ∧ 3/5 ≤ (ℳ₁) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hy (j) (hj : 6000 ≤ j) (hj' : j < k) :=
      ih j hj' hj (hj'.le.trans hu) (prior_bound hj'.le hb)
    have hv := (h.rise hs hk (by omega) (fun i hi hi' =>
      (guard_fire (hy i hi hi').1).out)).1
    refine ⟨?_,hv⟩
    rcases hk.eq_or_lt with rfl|hk
    · exact hr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have ht := h.trans (by omega : 4000 ≤ k) hb ((by norm_num : (3:ℝ)/10 ≤ 3/5).trans hv)
    refine ht.preserve le_rfl (legal _) h.win.gains (hy k (by omega) (by omega)).1 ?_
    rw [cross_ahead (by omega : 0 < k)]
    exact (hf.small k (by omega) (by omega)).le

end Course

end Relay
end Calendar
end Competing
