module
public import Solutions.Logic.Locked

/-! Actual incoming rows use the sender set with the receiving copy removed. The singleton feedback gate carries no self input. -/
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

def inputRow (U : Table Y) (x : Fin U.circuit.n → ℝ) (i : Fin U.circuit.n) : Row Y :=
  fun g => U.circuit.feed x g i

theorem sender_avg (i : Fin nn) {a b : ℝ}
    (hg : g ≠ fire) (ha : ∀ j, U.circuit.group j = g → a ≤ x j) (hb : ∀ j, U.circuit.group j = g → x j ≤ b) :
    U.inputRow x i g ∈ Set.Icc a b := by
  have hm := U.circuit.minimum g i
  have hh := Circuit.Valid.more (C := U.circuit) (x := g) hg
  have hp : (0:ℝ) < (U.circuit.senders g i).card := Nat.cast_pos.mpr (by omega)
  have hv := sum_le_sum (s := U.circuit.senders g i) fun j hj => ha j (U.circuit.eligible.mp hj).2
  have hu := sum_le_sum (s := U.circuit.senders g i) fun j hj => hb j (U.circuit.eligible.mp hj).2
  rw [sum_const,nsmul_eq_mul] at hv hu
  rw [inputRow,Circuit.feed,Set.mem_Icc,le_div_iff₀' hp,div_le_iff₀' hp]
  exact ⟨hv,hu⟩

theorem fed (i : Fin nn) {a : ℝ}
    (hg : g ≠ fire) (ha : ∀ j, U.circuit.group j = g → x j = a) :
    U.inputRow x i g = a := by
  have h := sender_avg i hg (x := x) (fun j hj => (ha j hj).ge) (fun j hj => (ha j hj).le)
  exact le_antisymm h.2 h.1

theorem fed_zero (i : Fin nn) (ha : ∀ j, U.circuit.group j = g → x j = 0) :
    U.inputRow x i g = 0 := by
  rw [inputRow,Circuit.feed,sum_eq_zero (fun j hj => ha j (U.circuit.eligible.mp hj).2),zero_div]

def Legal (U : Table Y) (x : Fin U.circuit.n → ℝ) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

theorem fed_unit (hx : U.Legal x) (i : Fin nn) (g : Gate Y) :
    U.inputRow x i g ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hh : (U.circuit.senders g i).card = 0
  · simp [inputRow,Circuit.feed,hh]
  have hp : (0:ℝ) < (U.circuit.senders g i).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)
  have hu := sum_le_sum (s := U.circuit.senders g i) fun j _ => (hx j).2
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  exact ⟨div_nonneg (sum_nonneg fun j _ => (hx j).1) hp.le,(div_le_one hp).mpr hu⟩

theorem mean_unit (hx : U.Legal x) (g : Gate Y) :
    U.circuit.avg x g ∈ Set.Icc (0:ℝ) 1 := by
  have hh := Circuit.avg_bound (C := U.circuit) (e := 1) (z := 0) (x := x) (g := g)
    (fun j _ => by rw [sub_zero,abs_of_nonneg (hx j).1];exact (hx j).2)
  rw [sub_zero] at hh
  exact ⟨div_nonneg (sum_nonneg fun j _ => (hx j).1) (Nat.cast_nonneg _),(le_abs_self _).trans hh⟩

theorem phys (i : Fin nn) (x y : Fin nn → ℝ) (m : ℝ) :
    U.circuit.net x y i + (if ext (U.circuit.group i) then 12 else 0 : ℝ)*g₂ m =
      U.eqn (U.inputRow x i) (U.inputRow y i) m (U.circuit.group i) := by
  rw [← U.equation,Circuit.argument,Circuit.net,U.circuit.signal]
  rfl

end Logic.Table
end Competing.Calendar
