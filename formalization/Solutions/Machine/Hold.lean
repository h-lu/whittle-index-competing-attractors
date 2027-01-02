module
public import Solutions.Machine.Counting

/-! At the first tick of the output phase, the computed register
has exactly its designated, time-limited value. All holds have
equal duration and expose complementary signals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
namespace Timer

variable {u : Base} {n s i j a b k d : ℕ} {c v : Analog}

def wait (u : Base) (n m : ℕ) (z : selector.State) : Clock := .inr (.inl (u,n,m,z))

theorem loading (u n m z) :
    Go (wait u n m z) m (wait u n 0 (selector.tick^[m] z)) := by
  induction m generalizing z with
  | zero => exact Go.zero _
  | succ m ih =>
    have h : Go (wait u n (m+1) z) 1 (wait u n m (selector.tick z)) := by
      simp [Go,next,load,wait]
    rw [iterate_succ_apply]
    exact (h.follow (ih _)).recast (by omega)

def overhead (s : ℕ) := 2*repetitions s + s^2

theorem prepared (hu : 0 < u.1) :
    Go (beginStage u) (overhead u.1) (first u (chosen u.1 u.2) (repetitions u.1-1)) := by
  have h := ((generate hu).follow (loading u (repetitions u.1) (repetitions u.1)
    (selector.start u))).step
  refine h.recast (by unfold overhead;have := repetitions_pos u.1;omega)

def hold (u : Base) (c : Analog) (n b k : ℕ) (v : Analog) (d : ℕ) :=
  showWord (u,(c,n),(b,k),v,d)

def runBit (u : Base) (c : Analog) (n b k : ℕ) (v : Analog) :=
  hold u c n b k v (u.1-1)

theorem hold_steps (j d) :
    Go (hold u c n b k v (d+j)) j (hold u c n b k v d) := by
  induction j with
  | zero => exact Go.zero _
  | succ j ih =>
    have h : Go (hold u c n b k v (d+(j+1))) 1 (hold u c n b k v (d+j)) := by
      rw [← add_assoc]
      simp [Go,hold,showWord,next,play]
    exact (h.follow ih).recast (by omega)

theorem bit_done (hu : 0 < u.1) :
    Go (runBit u c n b k v) u.1 (next (hold u c n b k v 0)) :=
  by
    have h := (hold_steps (u := u) (c := c) (n := n) (b := b) (k := k) (v := v) (u.1-1) 0).step
    rw [zero_add] at h
    exact h.recast (by omega)

def duplex (z : Analog) := (invert z,z)
theorem bit_visible (hj : j < u.1) :
    outputs (next^[j] (runBit u c n b k v)) = duplex (digit b v) := by
  unfold runBit
  rw [show u.1-1 = u.1-1-j+j by omega,
    show next^[j] _ = _ from hold_steps (u := u) (c := c) (n := n) (b := b) (k := k)
      (v := v) j (u.1-1-j)]
  rfl

theorem pop_encoded (k) : pop (encoded k) = encoded (k-1) := by
  apply Subtype.ext
  change read (((2:ℚ):ℝ)*unary k + ((-1:ℚ):ℝ)) = unary (k-1)
  push_cast
  cases k
  · norm_num [unary,read,Memory.clip]
  next n =>
    rw [Nat.add_sub_cancel,unary,show 2*(unary n/2+1/2)+ -1 = unary n by ring,
      read_of_mem (unary_bound n)]

theorem head_encoded (k) : (head (encoded k)).val = bit (decide (0 < k)) := by
  change read (((2:ℚ):ℝ)*unary k + ((0:ℚ):ℝ)) = _
  cases k
  · norm_num [unary,read,Memory.clip,bit]
  next n =>
    norm_num [unary,bit];exact read_one (by linarith [(unary_bound n).1])

end Timer
end Competing.Calendar.Machine
