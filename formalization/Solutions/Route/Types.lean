module
public import Solutions.Route.Activation

/-! At a gate slot the two incoming physical sums are selected by
lag type. At a marker the only contributing sender is the unique
fire copy, at its ordinary lag. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar
variable {X : Type} [Fintype X] (C : Circuit X)

def Circuit.output : Fin C.n := C.assign.symm (C.origin C.fire)
def takeAt {n} (x : ℕ → Fin n → ℝ) (t) (z : Label n) (d) (i) :=
  x (back t (wire i (z,d))) i

namespace Circuit
variable (w δ : ℚ)

theorem output_group : C.group C.output = C.fire := by
  rw [group,output,Equiv.apply_symm_apply];rfl

theorem Valid.fire_iff {C : Circuit X} (h : C.Valid) {i} :
    C.group i = C.fire ↔ i = C.output := by
  obtain ⟨j,hj⟩ := card_eq_one.mp h.fire_unique
  have he : C.output = j := mem_singleton.mp (hj ▸ (C.mem_pool.mpr C.output_group) :
    C.output ∈ ({j} : Finset _))
  rw [← C.mem_pool,hj,mem_singleton,he]

theorem Valid.return_sum {C : Circuit X} (h : C.Valid) (x t) :
    (C.layout.board w δ).received x t 0 =
      takeAt x t 0 false C.output / 4 := by
  rw [Board.received,sum_eq_single C.output]
  · change (∑ d, (C.matrix C.output (0,d):ℝ)*takeAt x t 0 d C.output) = _
    simp [C.marker,C.output_group];ring
  · intro i _ hi
    refine sum_eq_zero fun d _ => ?_
    change (C.matrix i (0,d):ℝ)*_ = _
    simp [C.marker,h.fire_iff,hi]
  simp

theorem slot_sum (x t) (i : Fin C.n) :
    (C.layout.board w δ).received x t i.succ =
      C.send (takeAt x t i.succ false) i false + C.send (takeAt x t i.succ true) i true := by
  rw [Board.received,sum_comm,Fintype.sum_bool,add_comm]
  simp only [Layout.board,layout,direct,send,takeAt]

theorem ordinary_take (x r d) (i j : Fin C.n) :
    takeAt x (date (r+1) d j.succ) j.succ false i = x (date r d i.succ) i := by
  rw [takeAt,back,wire,edge_ticks,← ordinary r d i.succ,Nat.add_sub_cancel]

theorem return_take (x r d) :
    takeAt x (date (r+1) d (0 : Label C.n)) 0 false C.output = x (date r d C.output.succ) C.output := by
  rw [takeAt,back,wire,edge_ticks,← ordinary r d C.output.succ,Nat.add_sub_cancel]

theorem cross_take (x r) (i j : Fin C.n) :
    takeAt x (date (r+1) true j.succ) j.succ true i = x (date r false i.succ) i ∧
    takeAt x (date (r+2) false j.succ) j.succ true i = x (date r true i.succ) i := by
  constructor
  · rw [takeAt,back,wire,edge_ticks,← (cross r i.succ j.succ).1,Nat.add_sub_cancel]
  rw [takeAt,back,wire,edge_ticks,← (cross r i.succ j.succ).2,Nat.add_sub_cancel]

end Circuit
end Competing.Calendar
