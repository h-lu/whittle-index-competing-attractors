module
public import Solutions.Detector.Channel

/-! Pick two copies in each positive group and take their actual
physical lags from an arbitrary input controller. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
namespace Logic.Table
open Gate
variable {Y : Type} [Fintype Y] (U : Table Y) {w δ : ℚ}

def receiver (a b : Bool) : Fin U.circuit.n :=
  U.circuit.assign.symm ⟨first a true,⟨if b then 1 else 0,by
    rw [U.count_first];have := U.circuit.large;split <;> omega⟩⟩

theorem group_receiver (a b) : U.circuit.group (U.receiver a b) = first a true := by
  simp [receiver,Circuit.group]

theorem diff_receiver (a b) : U.receiver a false ≠ U.receiver b true := by
  intro he
  have ht := congrArg U.circuit.assign he
  rw [receiver,receiver,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
  have hh := congrArg (fun j : U.circuit.Physical => j.2.val) ht
  simp at hh

def path (i : Fin U.circuit.n) (a b : Bool) :=
  Calendar.wire i ((U.receiver a b).succ,false)

theorem arrive (w δ i a b c) : (U.projection w δ).bit a (stamp i + ((U.path i b c).val+1)) =
    U.coeff a (U.receiver b c) :=
  seen_at .. 

variable {i : Fin U.circuit.n}

theorem distinct (hi : U.circuit.group i = input) (a b) :
    i.succ ≠ (U.receiver a b).succ := by
  intro h
  have hh := U.group_receiver a b
  rw [← Fin.succ_injective _ h,hi] at hh
  contradiction

theorem path_negative (hi : U.circuit.group i = input) (w δ a b) :
    (U.circuit.layout.board w δ).table.line (gate i) (U.path i a b) < 0 := by
  change (U.circuit.layout.board w δ).line (gate i) _ < _
  rw [Board.gate_line]
  change U.circuit.matrix.slope i _ < _
  rw [path,Network.value _ (U.distinct hi a b),U.negative hi (U.group_receiver ..)]
  exact div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr
    (lt_of_le_of_lt (Nat.zero_le _) U.circuit.abundance_bound))

def pairing (hi : U.circuit.group i = input) (w δ) :
    (U.projection w δ).Pairing (U.circuit.layout.board w δ).table (gate i) (stamp i) where
  left a := U.path i a false
  right a := U.path i a true
  separate a b he := by
    have hl := (wire_unique (U.distinct hi a false) he).2
    exact U.diff_receiver a b (Fin.succ_injective _ (congrArg Prod.fst hl))
  send k hk := by
    rcases hk with ⟨a,rfl⟩|⟨b,rfl⟩ <;> exact U.path_negative hi _ _ _ _
  left_pos a := by rw [U.arrive];exact U.positive_copy (U.group_receiver ..)
  right_pos a := by rw [U.arrive];exact U.positive_copy (U.group_receiver ..)
  left_zero a b h := by rw [U.arrive];exact U.other_copy (U.group_receiver ..) h
  right_zero a b h := by rw [U.arrive];exact U.other_copy (U.group_receiver ..) h

end Logic.Table
end Competing.Calendar
