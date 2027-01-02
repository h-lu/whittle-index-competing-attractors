module
public import Solutions.Relay.Choice

/-! With the positive lock present, the muted working and comparison registers switch off in one period. The clock saturates. -/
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

open Logic.Table
namespace step
variable (h : step U p q z η) (he : η ≤ 3/5) (hp : U.Legal p)
  (hc : U.Gains) (hh : U.Holds p)
include h he hp hh

include hc in
theorem saturate : Group U readings clock 1 := by
  apply h.force (by simp [internal])
  intro i hi
  rw [Logic.Table.eqn,power_eq hh (g := power) (Or.inl rfl),
    power_eq hh (g := mute) (Or.inr (Or.inl rfl)),sub_self,mul_zero]
  linarith [mul_nonneg (by linarith [hc.rate] : 0 ≤ R) (fed_unit hp i clock).1]

set_option maxHeartbeats 700000 in
theorem suppressed (hg : internal g) (hl : lit g = false)
    (hu : ¬lowGuard g) : Group U readings g 0 := by
  apply h.off hg
  intro i hi
  have hm := power_eq hh (g := mute) (Or.inr (Or.inl rfl)) i
  have hs := fed_unit hp i
  have hh' (j : Gate I) := (hs j).1
  have ht (j : Gate I) := (hs j).2
  have hd (e : Bool → Gate I) (d : Bool) :
      -1 ≤ sgn d*delta (U.inputRow p i) e ∧ sgn d*delta (U.inputRow p i) e ≤ 1 := by
    cases d <;> norm_num [sgn,sign,delta] <;>
      constructor <;> linarith only [hh' (e true),hh' (e false),ht (e true),ht (e false)]
  cases g
  case input => exact (hg.1 rfl).elim
  case outside => exact (hg.2 rfl).elim
  case alarm | conflict | fire => simp [lowGuard] at hu
  case power | mute | clock | ready => contradiction
  case latch b => cases b <;> first | contradiction | simp [lowGuard] at hu
  case work r =>
    rw [Logic.Table.eqn,hm]
    exact (U.P.sleep (hs _) (hs _) (hs _) (fun _ => hs _) r).trans (by linarith)
  case weight =>
    rw [Logic.Table.eqn,hm]
    linarith [ht power,ht weight,hh' (ready 3)]
  case tape =>
    rw [Logic.Table.eqn,hm]
    linarith [ht power,hh' input]
  case first d c =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,ht weight,(hd (first d) c).2]
  case toggle d c =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,hh' weight,ht (work (U.P.out d)),(hd (first d) c).2]
  case finalPair d c =>
    rw [Logic.Table.eqn,guardAt,hm,mul_add]
    linarith [ht power,ht weight,(hd (finalPair d) c).2,(hd (toggle d) c).2]
  case part d c =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,(hd (finalPair d) c).2]
  case mag d =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,ht (part d true),ht (part d false)]
  case offsetGate d =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,(hd mag d).2,hh' (time true),ht (weightCopy true)]
  case time d =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,ht (if d then time false else clock)]
  case weightCopy d =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,ht (if d then weightCopy false else weight)]
  case carry d =>
    rw [Logic.Table.eqn,guardAt,hm]
    linarith [ht power,ht (mag d)]

end step

end Relay
end Calendar
end Competing
