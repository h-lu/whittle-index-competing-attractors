module
public import Solutions.Calendar.Spacing

/-! Modulo the half-period a nonzero difference identifies both
endpoints. Modulo the full period it identifies the type of edge too. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar
open Memory
variable {n : ℕ}

def lift (n : ℕ) (b : Bool) := if b then half n else 0
def date (r : ℕ) (b : Bool) (i : Label n) := r * period n + lift n b + slot i
def lag (b : Bool) (i j : Label n) := period n + lift n b + slot j - slot i

theorem lift_le (n) (b) : lift n b ≤ half n := by cases b <;> simp [lift]
theorem lift_lt (n) (b) : lift n b < period n := by
  have := half_pos n
  unfold period
  exact (lift_le n b).trans_lt (by omega)

theorem lift_eq {a b} (h : lift n a = lift n b) : a = b := by
  have hp := half_pos n
  cases a <;> cases b <;> simp [lift] at * <;> omega

theorem shift (b) (i j : Label n) :
    slot i + lag b i j = period n + lift n b + slot j := by
  have := slot_lt i
  unfold lag period
  omega

theorem lag_range (b) (i j : Label n) :
    half n < lag b i j ∧ lag b i j < 2*period n := by
  have := slot_lt i
  have := slot_lt j
  have := lift_le n b
  unfold lag period
  omega

theorem lag_mod (b) (i j : Label n) : slot i + lag b i j ≡ slot j [MOD half n] := by
  rw [shift]
  have h : half n ∣ period n + lift n b := by
    cases b <;> simp [lift,period,show 2*half n + half n = 3*half n by ring]
  exact (Nat.modEq_zero_iff_dvd.mpr h).add_right _ |>.trans (by rw [zero_add])

theorem separated {i j k l : Label n} (h : i ≠ j) {b}
    (he : slot k + lag b i j ≡ slot l [MOD half n]) : i = k ∧ j = l := by
  have hv : slot k + slot j ≡ slot i + slot l [MOD half n] := ((lag_mod b i j).symm.add_left (slot k)).trans
    (by rw [add_left_comm];exact he.add_left (slot i))
  rcases sidon hv with ⟨hk,hj⟩|⟨_,hj⟩
  · exact ⟨hk.symm,hj⟩
  exact (h hj.symm).elim

theorem routed {i j k l : Label n} {a b} (h : i ≠ j)
    (he : lag a i j ≡ lag b k l [MOD period n]) : i = k ∧ j = l ∧ a = b := by
  have hh := he.of_mul_left 2 (n := half n)
  obtain ⟨rfl,rfl⟩ := separated h ((hh.add_left _).trans (lag_mod b k l))
  refine ⟨rfl,rfl,lift_eq (n := n) (Nat.ModEq.eq_of_lt_of_lt ?_ (lift_lt ..) (lift_lt ..))⟩
  have h1 := he.add_left (slot i)
  rw [shift,shift] at h1
  exact Nat.ModEq.rfl.add_left_cancel (Nat.ModEq.rfl.add_right_cancel h1)

theorem not_spare (i j : Label n) (b) (k : Fin (reserves n)) :
    ¬ (lag b i j ≡ spare k [MOD half n]) := by
  intro he
  exact (spare_blank k).excludes i j ((he.symm.add_left _).trans (lag_mod b i j))

theorem not_marker {i j : Label n} (h : i ≠ j) (b) : ¬ half n ∣ lag b i j := by
  intro he
  have h1 := ((Nat.modEq_zero_iff_dvd.mpr he).symm.add_left (slot i)).trans (lag_mod b i j)
  rw [add_zero] at h1
  exact h ((increasing _).injective (h1.eq_of_lt_of_lt (slot_lt i) (slot_lt j)))

theorem ordinary (r) (b) (i j : Label n) :
    date r b i + lag false i j = date (r+1) b j := by
  unfold date
  rw [add_assoc,shift]
  simp only [lift,Bool.false_eq_true,↓reduceIte]
  ring

theorem cross (r) (i j : Label n) :
    date r false i + lag true i j = date (r+1) true j ∧
    date r true i + lag true i j = date (r+2) false j := by
  unfold date
  rw [add_assoc,shift,add_assoc (r*period n + lift n true),shift]
  simp only [lift,Bool.false_eq_true,↓reduceIte,period]
  constructor <;> ring

abbrev Step (n : ℕ) := Age (memory n)
def ticks (s : Step n) := s.val+1

theorem ticks_inj (n : ℕ) : Function.Injective (ticks (n := n)) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

theorem ticks_range (k : Step n) : 0 < ticks k ∧ ticks k ≤ 2000*period n := by
  rw [← memory_eq]
  exact ⟨Nat.succ_pos _,k.isLt⟩

def edge (b : Bool) (i j : Label n) : Step n :=
  ⟨lag b i j - 1,by rw [memory_eq]; have := lag_range b i j;omega⟩

def extra (k : Fin (reserves n)) : Step n :=
  ⟨spare k - 1,by rw [memory_eq,period];have := (spare_blank k).range;omega⟩

@[simp] theorem edge_ticks (b) (i j : Label n) : ticks (edge b i j) = lag b i j := by
  change lag b i j - 1 + 1 = _
  have := lag_range b i j;omega

@[simp] theorem extra_ticks (k : Fin (reserves n)) : ticks (extra k) = spare k := by
  change spare k - 1 + 1 = _
  have := (spare_blank k).range;omega

theorem extra_inj (n) : Function.Injective (extra (n := n)) := by
  intro i j h
  have hh := congrArg ticks h
  rw [extra_ticks,extra_ticks] at hh
  exact Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel hh))

end Competing.Calendar
