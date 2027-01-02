module
public import Solutions.Machine.Repetition

/-! Exact stage and repetition dates for the finite system, from
stage one. All dates are independent of the quota register. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
namespace Timer
variable {u : Base} {n s i j a b k d : ℕ} {c v : Analog}

theorem copies (hu : 0 < u.1) (hj : j ≤ n) (c) :
    Go (first u c n) (j*width u.1) (first u c (n-j)) := by
  induction j with
  | zero => rw [zero_mul,Nat.sub_zero];exact Go.zero _
  | succ j ih =>
    have h := complete hu c (n-j)
    rw [after,ite_eq_left (decide_eq_true (by omega : 0 < n-j)),Nat.sub_sub] at h
    rw [Nat.succ_mul]
    exact (ih (by omega)).follow h

def duration (s) := overhead s + repetitions s * width s

theorem completed (hu : 0 < u.1) :
    Go (beginStage u) (duration u.1) (beginStage (u.1+1,u.2)) := by
  let c := chosen u.1 u.2
  let n := repetitions u.1 - 1
  have h := copies hu (le_refl n) c
  rw [Nat.sub_self] at h
  have hh : Go (first u c 0) (width u.1) (beginStage (u.1+1,u.2)) := complete hu c 0
  apply ((prepared hu).follow (h.follow hh)).recast
  rw [← Nat.succ_mul,show n.succ = repetitions u.1 by unfold n;have := repetitions_pos u.1;omega]
  rfl

def onset : ℕ → ℕ
  | 0 => 0
  | s+1 => onset s + if s = 0 then 0 else duration s

@[simp] theorem onset_one : onset 1 = 0 := rfl
theorem onset_succ (hs : 0 < s) : onset (s+1) = onset s + duration s := by
  rw [onset,ite_eq_right hs.ne']

theorem origin (v) (hs : 0 < s) : Go (start v) (onset s) (beginStage (s,v)) := by
  induction s,hs using Nat.le_induction with
  | base => exact Go.zero _
  | succ n hn ih =>
    rw [onset_succ hn]
    exact ih.follow (completed hn)

def day (s j i) := onset s + overhead s + j*width s + i*s
def view (v t) := outputs (next^[t] (start v))

theorem atDay (v) (hs : 0 < s) (hj : j < repetitions s) (hi : i < s+2) (hd : d < s) :
    view v (day s j i+d) = duplex (symbolAt (chosen s v) i) := by
  have h := ((origin v hs).follow (prepared hs)).follow
    (copies hs (show j ≤ repetitions s-1 by omega) (chosen s v))
  unfold view day
  rw [add_assoc _ (i*s),h.later]
  exact visible (u := (s,v)) hi hd (chosen s v) (repetitions s-1-j)

theorem payload_pop (k j) : pop^[j] (encoded k) = encoded (k-j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,pop_encoded,Nat.sub_sub]

def digitAt (e s i : ℕ) : Bool :=
  if i = 0 then true else if i = 1 then false else decide (i-2 < desired s e)

def pairBit (a : Bool) := duplex (encoded (if a then 1 else 0) |> head)

theorem pair_value (a) : ((pairBit a).1.val,(pairBit a).2.val) = (bit (!a),bit a) := by
  cases a <;> norm_num [pairBit,duplex,invert,head,affine,encoded,bit,unary,read,Memory.clip,clip]

theorem atHold (v) (hs : 0 < s) (hj : j < repetitions s) (hi : i < s+2) (hd : d < s)
    {e} (hv : chosen s v = encoded (desired s e)) :
    view v (day s j i+d) = pairBit (digitAt e s i) := by
  rw [atDay v hs hj hi hd,hv,symbolAt,digitAt,pairBit,payload_pop]
  congr 1
  apply Subtype.ext
  split_ifs <;> simp only [clip_zero,clip_one,head_encoded,bit] <;> split_ifs <;> simp_all

theorem fixed_hold (v) (hs : 0 < s) (hj : j < repetitions s) (a : Bool) (hd : d < s) :
    view v (day s j (if a then 0 else 1)+d) = pairBit a := by
  rw [atDay v hs hj (by split <;> omega) hd,pairBit]
  congr 1
  apply Subtype.ext
  cases a <;> simp [symbolAt,bit,head_encoded,read,Memory.clip]

end Timer
end Competing.Calendar.Machine
