module
public import Solutions.Calibration.Small
public import Solutions.Logic.Bounds

/-! The rational detector projection at each innovation residue.
A future reference birth contributes its bit excess. Marker errors
in the two lower controllers also contribute the action slope. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}

def stamp (j : Fin n) := slot j.succ
def whenGate (i : Pos n) := (chooseGate i).elim 0 stamp
theorem phase_lt (j : Fin n) : stamp j < period n := by
  unfold stamp period;have := slot_lt j.succ;omega

theorem phase_unique {i j : Fin n} (h : stamp i = stamp j) : i = j :=
  Fin.succ_injective n ((increasing n).injective h)

@[simp] theorem when_gate (j : Fin n) : whenGate (gate j) = stamp j := by
  simp [whenGate]

def sampleAt (w : Fin n → ℚ) (t : ℕ) :=
  ∑ j, if stamp j = t % period n then w j else 0

theorem sample_phase (w : Fin n → ℚ) (i) : sampleAt w (stamp i) = w i := by
  rw [sampleAt,Nat.mod_eq_of_lt (phase_lt i),sum_eq_single i]
  · simp
  · intro j _ hj;exact ite_eq_right (fun h => hj (phase_unique h))
  simp

theorem sample_mod (w : Fin n → ℚ) (t u) (h : t ≡ u [MOD period n]) :
    sampleAt w t = sampleAt w u := by unfold sampleAt;rw [show t%period n = _ from h]

theorem sample_nonzero {w : Fin n → ℚ} (h : sampleAt w r ≠ 0) :
    ∃ j, r ≡ stamp j [MOD period n] ∧ w j ≠ 0 := by
  unfold sampleAt at h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hj
  next he => exact ⟨j,by rw [Nat.ModEq,Nat.mod_eq_of_lt (phase_lt j),he],hj⟩
  contradiction

theorem ordinary_phase (i j : Fin n) :
    stamp i + ticks (Calendar.wire i (j.succ,false)) ≡ stamp j [MOD period n] := by
  rw [stamp,stamp,wire,edge_ticks,shift]
  simp [lift,Nat.ModEq]

def seen (w : Bool → Fin n → ℚ) (B : Board n) : Screen (2*n) where
  bit a := sampleAt (w a)
  control a t i :=
    sampleAt (fun j => w a j * ((if i ≤ gate j then 1 else 0)-1/2)) t +
      ∑ k : Step n, sampleAt (w a) (t+ticks k) *
        (if ref i then 0 else
          (if k ∈ samples n then B.table.α/2 else 0) +
            if t % period n = 0 then B.line i k else 0)

theorem seen_at (w : Bool → Fin n → ℚ) (B : Board n) (a i j) :
    (seen w B).bit a (stamp i + ticks (Calendar.wire i (j.succ,false))) = w a j :=
  (sample_mod _ _ _ (ordinary_phase i j)).trans (sample_phase ..)

end Competing.Calendar
