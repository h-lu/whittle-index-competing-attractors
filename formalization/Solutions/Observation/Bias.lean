module
public import Solutions.Observation.Tally

/-! A one-coordinate reservoir shift forces a lead using only the compulsory quarter-window. No loading or decoding hypothesis enters this bound. -/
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


variable (h : Comparison r p m v X Y E)
include h


theorem forced (hu : n+1 ≤ m) (hm : 0 ≤ M)
    (hx : ∀ i, i < n → -M ≤ X i d)
    (hg : ∀ i, n/2 ≤ i → i < 3*n/4 → R-M ≤ X i d) :
    Timed.mass (stay) (n/2) (3*n/4)*R - n*(M+E) ≤ Y n d := by
  have hb (i) (hi : i < n) : 0 ≤ (ΔY) i d+(M+E) := by
    have hv := le_min (neg_nonpos.mpr hm) (hx i hi)
    linarith only [hv,(h.partial_step i (by omega) d).1]
  rw [sub_le_iff_le_add,Timed.mass,sum_mul]
  have he : Y n d+n*(M+E) = ∑ i ∈ range n, ((ΔY) i d+(M+E)) := by
    rw [sum_add_distrib,sum_range_sub (fun j => Y j d),h.zero,sub_zero,sum_const,card_range,nsmul_eq_mul]
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Ico (n/2) (3*n/4) ⊆ range n by
      intro i hi;rw [mem_Ico] at hi;rw [mem_range];omega)
    (fun i hi _ => hb i (mem_range.mp hi)))
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  by_cases ht : Timed.fixed r p d i
  · have hh := h.exact_step i (by omega) d (ht v) d
    rw [ite_eq_left rfl] at hh
    dsimp only
    rw [mark,ite_eq_left ht,one_mul]
    linarith only [(abs_le.mp hh).1,hg i hl hr]
  simpa [mark,ht] using hb i (by omega)

theorem tilted (hu : n+1 ≤ m) (hm : 0 ≤ M)
    (hx : ∀ i, i < n → -M ≤ X i d)
    (ho : ∀ i, i < n → |X i (!d)| ≤ M)
    (hg : ∀ i, n/2 ≤ i → i < 3*n/4 → R-M ≤ X i d) :
    Timed.mass (stay) (n/2) (3*n/4)*R - 2*n*(M+E) ≤ (adv) n d := by
  linarith only [h.forced hu hm hx hg,h.cap hu ho,le_abs_self (Y n d)]

end Comparison

end Relay
end Calendar
end Competing
