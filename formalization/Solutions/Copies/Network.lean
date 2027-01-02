module
public import Solutions.Copies.Count

/-! Divide each coefficient over its actual senders. The excluded
sender is the receiving copy itself. Only the unique fire copy has
a wire to a marker. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] (C : Circuit X)

def senders (x) (j) := (C.pool x).erase j

theorem eligible {x i j} : i ∈ C.senders x j ↔ i ≠ j ∧ C.group i = x := by
  simp [senders]

theorem removed (j) : (C.senders (C.group j) j).card = C.number (C.group j) - 1 := by
  rw [senders,card_erase_of_mem (by simp),pool_size]

theorem unchanged {j x} (hx : C.group j ≠ x) : C.senders x j = C.pool x :=
  erase_eq_of_notMem (by simpa)

theorem minimum (x j) : C.number x - 1 ≤ (C.senders x j).card := by
  by_cases he : C.group j = x
  · rw [← he,C.removed]
  rw [C.unchanged he,pool_size];omega

def part (x) (j : Fin C.n) (d) := C.coef x (C.group j) d / (C.senders x j).card

def edgeValue (i j : Fin C.n) (d) := if i = j then 0 else C.part (C.group i) j d

def matrix : Network C.n := fun i p => Fin.cases
  (if C.group i = C.fire ∧ p.2 = false then 1/4 else 0)
  (fun j => C.edgeValue i j p.2) p.1

def layout : Layout C.n where
  W := C.matrix
  input i := decide (C.group i = C.inp)
  ext i := C.ext (C.group i)
  cost i := C.cost (C.group i)

theorem direct (i) (j : Fin C.n) (d) : C.matrix i (j.succ,d) = C.edgeValue i j d := by
  simp [matrix]

theorem marker (i d) :
    C.matrix i (0,d) = if C.group i = C.fire ∧ d = false then 1/4 else 0 := by
  simp [matrix]

theorem no_loop (i : Fin C.n) (p : Port C.n) (h : i.succ = p.1) : C.matrix i p = 0 := by
  rcases p with ⟨j,d⟩
  change i.succ = j at h
  subst j
  rw [direct,edgeValue,ite_eq_left rfl]

theorem input_pool (w δ) : (C.layout.board w δ).inputs = C.pool C.inp := by
  ext i
  simp [Board.inputs,Layout.board,layout]

theorem last_input : C.layout.input C.lowest = true :=
  decide_eq_true C.bottom

variable {C}
namespace Valid
variable (h : C.Valid)
include h

theorem reader_count : 2*(C.pool C.tape).card < C.abundance := by
  rw [pool_size]
  have := C.other_count h.reader
  have := C.abundance_bound
  omega

theorem tape (w δ) : 2*(C.pool C.tape).card < (C.layout.board w δ).inputs.card := by
  rw [C.input_pool,C.pool_size C.inp,input_count]
  exact h.reader_count

theorem fire_unique : (C.pool C.fire).card = 1 := by simp [number,h.source.symm]

theorem fire_no (i j d) (he : C.group i = C.fire) : C.edgeValue i j d = 0 := by
  simp [edgeValue,part,he,h.terminal]

theorem no_input (i j d) (he : C.group j = C.inp) : C.edgeValue i j d = 0 := by
  simp [edgeValue,part,he,h.noInput]

theorem portion (x j d) : |C.part x j d| ≤ 1/4 := by
  by_cases hf : x = C.fire
  · rw [hf,part,h.terminal,zero_div,abs_zero];norm_num
  have hc : C.copies ≤ C.number x := by
    rw [number,ite_eq_right hf]
    split
    · have := C.abundance_bound;omega
    exact le_rfl
  have hm := C.minimum x j
  have hl := C.large
  have ht : 0 < ((C.senders x j).card:ℚ) := by
    exact_mod_cast (show 0 < (C.senders x j).card by omega)
  have hu : (C.copies:ℚ) ≤ (C.senders x j).card+1 := by
    exact_mod_cast (show C.copies ≤ (C.senders x j).card+1 by omega)
  rw [part,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  linarith [C.enough x (C.group j) d]

theorem valid : C.matrix.Valid := by
  refine ⟨C.no_loop,?_⟩
  rintro i ⟨j,d⟩
  cases j using Fin.cases with
  | zero => rw [C.marker];split <;> norm_num
  | succ j =>
    rw [C.direct,edgeValue]
    split
    · norm_num
    exact h.portion _ _ _

theorem cross_value (i j) : 0 ≤ C.matrix i (j,true) := by
  cases j using Fin.cases with
  | zero => simp [marker]
  | succ j =>
    rw [C.direct,edgeValue]
    split
    · exact le_rfl
    exact div_nonneg (h.cross ..) (by positivity)

end Valid
end Competing.Calendar.Circuit
