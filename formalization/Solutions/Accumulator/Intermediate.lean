module
public import Solutions.Accumulator.Residual

/-! Every nominal register approaches the same intermediate orbit used for the covariance. The threshold time can be chosen independently of the input. -/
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

variable {g' : Bool → Gate I}
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

local notation "D₀" => ((U.P.sensitivity:ℝ)+1)
local notation "initD" => Circuit.avg C ((A) (a+1)) (ready 0)
local notation "initT" => Circuit.avg C ((A) (a+1)) tape

variable {rest : I → ℚ}

namespace Approach
variable (h : Approach U w δ β y T a b η m rest s e)
include h

set_option maxHeartbeats 700000 in
theorem register (hk : s+3 ≤ k) (hu : k ≤ m) (g : Gate I) :
    Around U ((A) k) g (Logic.Table.interim rest (β/w) g) (8*e) := by
  have ha := h.early;have hs := h.start;have hl := h.relaxed.1
  have hp := h.nonneg
  have ht : 0 ≤ 8*e := by positivity
  have he := (h.tiny (by omega : s ≤ k) hu).1
  have hc := h.unmuted (by omega : 6000 ≤ k) hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hu' : U.Legal ((A) (k+1)) := legal _
  cases g <;> norm_num [Logic.Table.interim,Logic.Table.standard]
  case input => exact (h.input_row (by omega) hu).mono (by linarith)
  case tape =>
    have hw : Around U ((A) (k+1)) tape (Calendar.read (β/w)) (2*η) :=
      fun _ hi => h.loaded (by omega) hu hi
    rw [read_of_mem h.quota] at hw
    exact hw.mono (by linarith)
  case work r => exact (h.working (by omega) hu r).mono (by linarith)
  case outside => exact (h.outside_row (by omega) hu).around ht
  case power => exact (h.power_on (by omega) hu).around ht
  case conflict => exact hc.clear.around ht
  case alarm => exact hc.alarm.around ht
  case fire => exact hc.fire.around ht
  case mute => exact hc.silent.around ht
  case ready r => exact (h.ready_on r (by omega) hu).around ht
  case latch r => exact (h.shut h.closed (by omega) hu (by omega) r).around ht
  case clock => exact ((h.clock_mean (by omega) hu).zero hu').mono (by linarith)
  case weight => exact ((h.weight_mean (by omega) hu).zero hu').mono (by linarith)
  case first d c => exact ((h.signed (by omega) hu d c).1.zero hu').mono (by linarith)
  case toggle d c => exact ((h.signed (by omega) hu d c).2.1.zero hu').mono (by linarith)
  case finalPair d c => exact ((h.signed (by omega) hu d c).2.2.zero hu').mono (by linarith)
  case part d c => exact ((h.part_small (by omega) hu d c).zero hu').mono (by linarith)
  case mag d => exact ((h.mag_small (by omega) hu d).zero hu').mono (by linarith)
  case time c =>
    cases c
    · exact ((h.delays (by omega) hu).1.zero hu').mono (by linarith)
    exact ((h.delays₂ (by omega) hu).1.zero hu').mono (by linarith)
  case weightCopy c =>
    cases c
    · exact ((h.delays (by omega) hu).2.zero hu').mono (by linarith)
    exact ((h.delays₂ (by omega) hu).2.zero hu').mono (by linarith)
  case carry d => exact (h.final_rows (by omega) hu d).1.zero hu'
  case offsetGate d => exact (h.final_rows (by omega) hu d).2.zero hu'

theorem intermediate (hk : s+3 ≤ k) (hu : k ≤ m) (i : Fin nn) :
    |(A) k i - U.periodRow rest (β/w) i| ≤ 8*e :=
  h.register hk hu _ i rfl

end Approach

end Relay
end Calendar
end Competing
