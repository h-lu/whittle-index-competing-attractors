module
public import Solutions.Observation.Compare
public import Solutions.Timed.Schedule

/-! Accumulation of the two deterministic error bounds along a pre-decision path. -/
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


theorem increment (hk : k+2 ≤ m) (hx : |X k d| ≤ M) :
    |(ΔY) k d| ≤ M+E := by
  have hg := h.partial_step k hk d
  have hn := (abs_nonneg _).trans hx
  have hl := le_min (neg_nonpos.mpr hn) (abs_le.mp hx).1
  have hu := max_le hn (abs_le.mp hx).2
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hg.1,hg.2]

theorem variation (hl : k ≤ l) (hu : l+1 ≤ m) (hx : ∀ i, i < l → |X i d| ≤ M) :
    |Y l d-Y k d| ≤ ((l:ℝ)-k)*(M+E) := by
  induction l,hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have ht := h.increment hu (hx l (by omega))
    have hh := ih (by omega) fun i hi => hx i (by omega)
    rw [abs_le]
    push_cast
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem cap (hu : l+1 ≤ m) (hx : ∀ i, i < l → |X i d| ≤ M) :
    |Y l d| ≤ l*(M+E) := by simpa [h.zero] using h.variation (Nat.zero_le l) hu hx

theorem stable (d : Bool) (hl : k ≤ l) (hu : l+1 ≤ m)
    (hx : ∀ i, i < l → ∀ d, |X i d| ≤ M) :
    (adv) k d - 2*((l:ℝ)-k)*(M+E) ≤ (adv) l d := by
  have hh (c) := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans
    (h.variation hl hu (fun i hi => hx i hi c)))
  linarith only [(hh d).1,(hh (!d)).2]

theorem missed (hk : k+2 ≤ m) (hx : |X k d| ≤ M) :
    |(ΔY) k d - (pick) k * X k d| ≤ E + (miss) k * (2*M) := by
  by_cases hb : bad r p v k
  · have ht := abs_le.mp (h.increment hk hx)
    have hm := (abs_nonneg _).trans hx
    dsimp only
    rw [show mark (bad r p v k) = 1 by simp [mark,hb],mark,abs_le]
    split <;> constructor <;> linarith only [ht.1,ht.2,hm,(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hh := h.exact_step k hk _ (good_chosen hb) d
  simpa [mark,hb,eq_comm,ite_mul] using hh

theorem tally (hu : n+1 ≤ m) (hx : ∀ i, i < n → |X i d| ≤ M) :
    |Y n d - ∑ j ∈ range n, (pick) j * X j d| ≤ n*E + Timed.mass (miss) 0 n * (2*M) := by
  have hh := (abs_sum_le_sum_abs (fun j => (ΔY) j d - (pick) j * X j d) (range n)).trans
    (sum_le_sum fun j hj => h.missed (by have := mem_range.mp hj;omega) (hx j (mem_range.mp hj)))
  rw [sum_sub_distrib, sum_range_sub (fun j => Y j d), h.zero,sub_zero,sum_add_distrib,
    sum_const, card_range,nsmul_eq_mul,← sum_mul] at hh
  simpa [Timed.mass,Nat.Ico_zero_eq_range] using hh

omit h in
theorem trailing (hr : Timed.Regular r p e₀ s n v F) (hi : k < n) :
    |∑ j ∈ Ico k n, ((pick) j - fraction d e₀ s)| ≤ F*n := by
  have hh := hr.2 d k n hi.le le_rfl
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hi.le]
  exact hh

theorem tracking (hr : Timed.Regular r p e₀ s n v F) (hu : n+1 ≤ m)
    (hx : ∀ i, i < n → |X i d| ≤ M) (hm : 0 ≤ M)
    (hw : |∑ j ∈ range n, ((pick) j - fraction d e₀ s)*X j d| ≤ R) :
    |Y n d - fraction d e₀ s * (∑ j ∈ range n, X j d)| ≤
      n*E + F*n * (2*M) + R := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hw
  have hh := (h.tally hu hx).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hr.1 (by positivity : 0 ≤ 2*M)) _)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp hw).1,(abs_le.mp hw).2]

end Comparison

end Relay
end Calendar
end Competing
