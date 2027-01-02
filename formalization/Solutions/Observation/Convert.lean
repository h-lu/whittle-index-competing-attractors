module
public import Solutions.Observation.Tally
public import Solutions.Gaussian.Equality

/-! Convert interval discrepancy plus the triangular statistic to the signed absolute-value comparison, including the two endpoints. -/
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


open Machine Machine.Timed
namespace Comparison
variable {m p e₀ : ℕ} {v : Analog} {X Y : ℕ → Bool → ℝ} {E M R F u₀ : ℝ} {d c : Bool}

local notation "pick" => fun t => mark (chosenBit r p v t = d)
local notation "miss" => fun t => mark (bad r p v t)
local notation "stay" => fun t => mark (Timed.fixed r p d t)
local notation "ΔY" => fun t d => Y (t+1) d-Y t d
local notation "adv" => fun t d => |Y t d|-|Y t (!d)|


def weightOf (u : ℝ) (d : Bool) := if d then u else 1-u

theorem weight_near (hf : |(Tape.h e₀ s:ℝ) - u₀| ≤ F) (d : Bool) :
    |fraction d e₀ s - weightOf u₀ d| ≤ F := by
  cases d <;> simp only [weightOf,fraction,Bool.false_eq_true,ite_true,ite_false]
  · rw [show 1-(Tape.h e₀ s:ℝ) - (1-u₀) = -((Tape.h e₀ s:ℝ)-u₀) by ring,abs_neg];exact hf
  exact hf


variable (h : Comparison r p m v X Y E)
include h

theorem weighted (hr : Timed.Regular r p e₀ s n v F) (hu : n+1 ≤ m)
    (hf : |(Tape.h e₀ s:ℝ) - u₀| ≤ F)
    (hx : ∀ i, i < n → |X i d| ≤ M) (hm : 0 ≤ M)
    (hw : |∑ j ∈ range n, ((pick) j - fraction d e₀ s)*X j d| ≤ R) :
    |Y n d - weightOf u₀ d * (∑ j ∈ range n, X j d)| ≤
      n*E + 3*F*n*M + R := by
  have hh := h.tracking hr hu hx hm hw
  have hs : |∑ j ∈ range n, X j d| ≤ n*M := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using (sum_le_sum (s := range n) (g := fun _ => M)
      (fun j hj => hx j (mem_range.mp hj)))
  have ht := mul_le_mul (weight_near hf d) hs (abs_nonneg _) ((abs_nonneg _).trans hf)
  rw [← abs_mul,sub_mul] at ht
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2]

omit h in
theorem advantage (d : Bool) {A : ℝ} {Z : Competing.V 2}
    (ha : 0 ≤ A) (hu : u₀ ∈ Set.Icc (0:ℝ) 1)
    (h₁ : |Y n true - weightOf u₀ true * (A * Z 1)| ≤ R)
    (h₀ : |Y n false - weightOf u₀ false * (A * Z 0)| ≤ R) :
    A * (sgn d * Gauss.lead u₀ Z) - 2*R ≤ (adv) n d := by
  have ht := (abs_abs_sub_abs_le_abs_sub _ _).trans h₁
  have hf := (abs_abs_sub_abs_le_abs_sub _ _).trans h₀
  simp only [weightOf,ite_true,Bool.false_eq_true,ite_false,abs_mul,abs_of_nonneg hu.1,
    abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hu.2)] at ht hf
  cases d <;> norm_num [sgn,sign,Gauss.lead] <;> linarith only [(abs_le.mp ht).1,
    (abs_le.mp ht).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

end Comparison

end Relay
end Calendar
end Competing
