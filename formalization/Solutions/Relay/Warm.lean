module
public import Solutions.Relay.Clear
public import Solutions.Relay.Switch

/-! Sharper two-sided update when the old and new heat factors are saturated. No assumption on the opposite marker is needed. -/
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

theorem prior_bound (hk : k ≤ l) (hb : l*period n+half n ≤ T) :
    k*period n+half n ≤ T := (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _).trans hb

theorem legal (k : ℕ) : U.Legal ((A) k) := Logic.Table.rowLegal w δ y _

theorem Group.out {x : ℝ} (h : Group U p fire x) : p (C).output = x :=
  h _ (C).output_group

namespace Course
variable (h : Course U w δ β y T)
include h

theorem trans (hk : 4000 ≤ k) (hb : (k+1)*L+H ≤ T)
    (hv : 3/10 ≤ (ℳ) (k+1)) :
    step U ((A) k) ((X) k) ((Zₗ) (k+1)) (3/5) := by
  have hw := h.coarse (length_of (by omega : 4000 ≤ k+1)) hb (mod_pair _ _)
    (h.hot (by omega) hv)
  rwa [Nat.succ_mul,Nat.add_sub_cancel,← Nat.succ_mul] at hw

theorem value (hk : 4000 ≤ k) (hb : k*L+H ≤ T) (hv : 3/10 ≤ (ℳ) k) :
    |(M) ((A) k) input - (1/2-β/w)| ≤ 1/1000 := by
  apply Circuit.tracking («C» := U.circuit) h.input_mem
  intro i hi
  obtain ⟨ha,hr⟩ := h.direct (length_of hk) hb (mod_pair _ _) i
  have hh := U.valid.input_eq h.win.valid h.win.safe hi (by rfl) ha hr β
  have ht := length_of (n := nn) hk
  exact ⟨_,h.win.shiftSmall (by have := span_pos nn;omega : S+1 ≤ k*L+slot i.succ)
    (by have := slot_lt i.succ;omega) ((h.hot (by omega) hv).heat_one (by omega) i),
    congrArg Calendar.read hh⟩

theorem sharp (hk : 4000 ≤ k) (hb : (k+1)*L+H ≤ T)
    (hu : 3/10 ≤ (ℳ) k) (hv : 3/10 ≤ (ℳ) (k+1)) :
    step U ((A) k) ((X) k) ((Zₗ) (k+1)) (1/500) := by
  have ha := h.value hk (prior_bound (by omega) hb) hu
  intro i hi
  have ht := length_of (n := nn) (by omega : 4000 ≤ k+1)
  have hw := h.win.shiftSmall (by have := span_pos nn;omega : S+1 ≤ (k+1)*L+slot i.succ)
    (by have := slot_lt i.succ;omega) ((h.hot (by omega) hv).heat_one (by omega) i)
  have he := h.slot_eq ht hb (mod_pair _ _) hi.1
  rw [noExt hi,show (k+1)*L-L = k*L by rw [Nat.succ_mul,Nat.add_sub_cancel]] at he
  dsimp only [pre];rw [he,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

end Course

end Relay
end Calendar
end Competing
