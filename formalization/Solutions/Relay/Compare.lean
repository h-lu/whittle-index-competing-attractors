module
public import Solutions.Relay.Difference

/-! Recover the minimum of the clock surplus and the signed difference, with twenty units of accumulated preclip error. -/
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

variable {z₁ z₂ z₃ : Fin U.circuit.n → ℝ}
local notation "p₁" => Calendar.read ∘ z₁
local notation "p₂" => Calendar.read ∘ z₂
local notation "p₃" => Calendar.read ∘ z₃

theorem sign_bound (d : Bool) (h : |x| ≤ e) : |sgn d*x| ≤ e := by
  cases d <;> norm_num [sgn,sign,abs_neg] <;> exact h

theorem compare_id {t : ℝ} (hx : x ≤ 1) (ht : -1 ≤ t) :
    x - 2*Calendar.read ((x-t)/2) = min t x := by
  rcases le_total t x with h|h
  · rw [min_eq_left h,read_of_mem (show (x-t)/2 ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith,by linarith⟩)];ring
  rw [min_eq_right h,read_zero (by linarith)];ring

theorem minimum (hp : U.Legal p) (d : Bool) :
    sgn d*difference U p - 2*Calendar.read ((sgn d*difference U p-balance U p)/2) =
      request U p d := by
  apply compare_id
  · have hh := (abs_le.mp (tval_bound hp true))
    have hk := tval_bound hp false
    unfold difference
    cases d <;> norm_num [sgn,sign] <;>
      linarith [abs_nonneg (tval U p true),abs_nonneg (tval U p false),tval_bound hp true]
  unfold balance
  linarith [(Logic.Table.mean_unit hp clock).1,(Logic.Table.mean_unit hp weight).2]

theorem combine_errors {a b c e f : ℝ} (h : |a-b| ≤ e) (hh : |b-c| ≤ f) :
    |a-c| ≤ e+f := (abs_sub_le ..).trans (add_le_add h hh)

namespace On
variable (h : On U p z₁ η) (h₂ : On U (Calendar.read ∘ z₁) z₂ η)
  (h₃ : On U (Calendar.read ∘ z₂) z₃ η)
include h h₂

theorem second (d : Bool) : |(M) p₂ (mag d) - (|tval U p d|)| ≤ 3*η := by
  have ht := tval_bound h.legal d
  have hu := (h.parts d true).mean
  have hv := (h.parts d false).mean
  rw [show 3*η = η+(η+η) by ring]
  refine (recenter (h₂.magnitude d) ⟨abs_nonneg _,ht⟩ ?_).mean
  rw [← both_parts ht,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem timer :
    |(M) p₂ (time true) - (M) p clock| ≤ η+η ∧
    |(M) p₂ (weightCopy true) - (M) p weight| ≤ η+η :=
  ⟨combine_errors (h₂.delay true).1.mean (h.delay false).1.mean,
    combine_errors (h₂.delay true).2.mean (h.delay false).2.mean⟩

theorem subtract (d : Bool) :
    |sgn d*delta ((M) p₂) mag - sgn d*difference U p| ≤ 6*η := by
  rw [← mul_sub]
  apply sign_bound
  unfold delta difference
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (h.second h₂ true)).1,(abs_le.mp (h.second h₂ true)).2,
    (abs_le.mp (h.second h₂ false)).1,(abs_le.mp (h.second h₂ false)).2]

include h₃
theorem last_offset (d : Bool) :
    |(M) p₃ (offsetGate d) - Calendar.read ((sgn d*difference U p-balance U p)/2)| ≤ 6*η := by
  obtain ⟨ht,hw⟩ := h.timer h₂
  rw [show 6*η = η+5*η by ring]
  refine combine_errors (h₃.offset d).mean (clip_error ?_)
  rw [balance,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp (h.subtract h₂ d)).1,(abs_le.mp (h.subtract h₂ d)).2]

theorem last_carry (d : Bool) :
    |sgn d*delta ((M) p₃) carry - sgn d*difference U p| ≤ 8*η := by
  have hu := combine_errors (h₃.transfer true).mean (h.second h₂ true)
  have hv := combine_errors (h₃.transfer false).mean (h.second h₂ false)
  rw [← mul_sub]
  apply sign_bound
  unfold delta difference
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem compare (d : Bool) :
    |sgn d*delta ((M) p₃) carry - 2*(M) p₃ (offsetGate d) - request U p d| ≤ 20*η := by
  rw [← minimum h.legal,abs_le]
  have hu := h.last_offset h₂ h₃ d
  have hv := h.last_carry h₂ h₃ d
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

end On

end Relay
end Calendar
end Competing
