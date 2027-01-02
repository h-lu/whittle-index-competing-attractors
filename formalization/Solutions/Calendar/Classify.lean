module
public import Solutions.Calendar.Samples

/-! Classification relative to either marker. Opposite slots have a
small positive effect. The opposite marker itself has none. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Calendar
variable {n : ℕ}

def findSlot (n r : ℕ) : Option (Fin n) :=
  if h : ∃ j : Fin n, slot j.succ = r then some h.choose else none

theorem found (i : Fin n) : findSlot n (slot i.succ) = some i := by
  have h : ∃ j : Fin n, slot j.succ = slot i.succ := ⟨i,rfl⟩
  rw [findSlot,dite_eq_left h]
  exact congrArg some (Fin.succ_injective _ ((increasing n).injective h.choose_spec))

theorem find_iff {r} {i : Fin n} : findSlot n r = some i ↔ slot i.succ = r := by
  constructor
  · unfold findSlot
    split
    next h =>
      intro he;rw [← Option.some.inj he]
      exact h.choose_spec
    simp
  intro h
  rw [← h,found]

inductive Mode (n : ℕ)
  | marker
  | opposite
  | direct (i : Fin n)
  | weak (i : Fin n)
  | other
  deriving DecidableEq

def mode (n r : ℕ) : Mode n :=
  if r = 0 then .marker else if r = half n then .opposite else
  if r < half n then
    match findSlot n r with
    | none => .other
    | some i => .direct i
  else
    match findSlot n (r-half n) with
    | none => .other
    | some i => .weak i

@[simp] theorem mode_marker (n) : mode n 0 = .marker := by simp [mode]
@[simp] theorem mode_opposite (n) : mode n (half n) = .opposite := by
  simp [mode,(half_pos n).ne']

@[simp] theorem mode_direct (i : Fin n) : mode n (slot i.succ) = .direct i := by
  simp [mode,(slot_pos i).ne',(slot_lt i.succ).ne,slot_lt,found]

@[simp] theorem mode_weak (i : Fin n) : mode n (half n + slot i.succ) = .weak i := by
  have h := slot_pos i
  rw [mode,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel_left,found]

theorem blank.mode_other {r} (h : blank n r) : mode n r = .other := by
  have hh : findSlot n r = none := by
    cases he : findSlot n r
    · rfl
    next j => exact ((slot_bound j.succ).not_gt ((find_iff.mp he).symm ▸ h.1)).elim
  simp [mode,h.range.1.ne',h.range.2.ne,h.range.2,hh]

theorem blank.opposite_other {r} (h : blank n r) : mode n (half n+r) = .other := by
  have hh : findSlot n r = none := by
    cases he : findSlot n r
    · rfl
    next j => exact ((slot_bound j.succ).not_gt ((find_iff.mp he).symm ▸ h.1)).elim
  have hp := h.range.1
  rw [mode,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel_left,hh]

theorem other_iff {r} (hr : r < period n) :
    mode n r = .other ↔ ∀ i : Label n, ¬ r ≡ slot i [MOD half n] := by
  have hf (s) (hs : s < half n) (h : s ≠ 0) :
      findSlot n s = none ↔ ∀ i : Label n, ¬ s ≡ slot i [MOD half n] := by
    constructor
    · intro hnone i he
      have he' := he.eq_of_lt_of_lt hs (slot_lt i)
      cases i using Fin.cases with
      | zero => exact h (he'.trans (slot_zero n))
      | succ j => rw [he',found] at hnone;contradiction
    intro hh
    cases he : findSlot n s
    · rfl
    next i => exact (hh i.succ (by rw [find_iff.mp he])).elim
  by_cases hz : r = 0
  · subst r
    exact iff_of_false (by simp) (fun he => he 0 (by simp [Nat.ModEq]))
  by_cases hh : r = half n
  · subst r
    exact iff_of_false (by simp) (fun he => he 0 (by simp [Nat.ModEq]))
  by_cases hs : r < half n
  · rw [mode,ite_eq_right hz,ite_eq_right hh,ite_eq_left hs,← hf _ hs hz]
    cases findSlot n r <;> simp
  unfold period at hr
  have hc : r ≡ r-half n [MOD half n] :=
    (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
      (show half n ∣ r-(r-half n) by rw [Nat.sub_sub_self (by omega)]) |>.symm
  have ha : (∀ i : Label n, ¬r ≡ slot i [MOD half n]) ↔
      (∀ i : Label n, ¬r-half n ≡ slot i [MOD half n]) :=
    forall_congr' fun i => not_congr ⟨hc.symm.trans,hc.trans⟩
  rw [mode,ite_eq_right hz,ite_eq_right hh,ite_eq_right hs,ha,
    ← hf (r-half n) (by omega) (by omega)]
  cases findSlot n (r-half n) <;> simp

end Competing.Calendar
