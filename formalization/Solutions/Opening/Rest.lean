module
public import Solutions.Opening.Feed

/-! Margins for an unpowered row. Only the budget input may be nonzero. The opposite side may be arbitrary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] {U : Table Y}
local notation "nn" => U.circuit.n
variable {i : Fin U.circuit.n} {g : Gate Y} {x y : Fin U.circuit.n → ℝ}

def Rest (U : Table Y) (x : Fin U.circuit.n → ℝ) :=
  ∀ i, U.circuit.group i ≠ input → x i = 0

theorem net_eq (i : Fin nn) (x y : Fin nn → ℝ) :
    U.circuit.net x y i = U.eqn (U.inputRow x i) (U.inputRow y i) 0 (U.circuit.group i) := by
  have hz : g₂ 0 = 0 := read_zero (by norm_num)
  simpa only [hz,mul_zero,add_zero] using U.phys i x y 0

theorem idle (hg : U.Gains) {z v : Row Y} (hz : ∀ i, i ≠ input → z i = 0)
    (hi : 0 ≤ z input) (hv : v power ≤ 1) (hx : g ≠ input) :
    U.eqn z v 0 g + (if ext g then 15/2 else 0 : ℝ) ≤ -1 := by
  rw [← equation,sum_formula]
  have hm : eval z (U.main g) ≤ 0 := by
    rw [eval,sum_eq_single input,U.use]
    · split <;> push_cast <;> linarith
    · intro j _ hj; rw [hz j hj,mul_zero]
    simp
  have h₀ : g₂ 0 = 0 := read_zero (by norm_num)
  rw [h₀,mul_zero,add_zero]
  have he : eval v (opp g) - U.price g + (if ext g then 15/2 else 0 : ℝ) ≤ -1 := by
    cases g
    case input => exact (hx rfl).elim
    all_goals norm_num [opp,price,ext]
    all_goals linarith [hg.rate]
  linarith

theorem rest (hg : U.Gains) (hx : U.Legal x) (hy : U.Legal y) (hr : U.Rest x)
    (hi : U.circuit.group i ≠ input) :
    U.circuit.net x y i + (if ext (U.circuit.group i) then 15/2 else 0 : ℝ) ≤ -1 := by
  rw [net_eq]
  exact idle hg (fun _ hn => fed_zero _ (fun j hj => hr j (hj ▸ hn)))
    (fed_unit hx i input).1 (fed_unit hy i power).2 hi

end Logic.Table
end Competing.Calendar
