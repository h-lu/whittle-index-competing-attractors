module
public import Solutions.Machine.Hold

/-! A complete repetition consists of the two fixed bits 1 and 0
followed by s payload bits. No transition cost between holds. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
namespace Timer
variable {u : Base} {n s i j a b k d : ℕ} {c v : Analog}

def after (u : Base) (c : Analog) (n : ℕ) :=
  if decide (0 < n) then first u c (n-1) else beginStage (u.1+1,u.2)

def second (u : Base) (c : Analog) (n) := runBit u c n 1 (u.1-1) c
def present (u : Base) (c : Analog) (n j) :=
  runBit u c n 0 (u.1-1-j) (pop^[j] c)

theorem second_step (hu : 0 < u.1) (c n) :
    Go (first u c n) u.1 (second u c n) :=
  bit_done (c := c) (n := n) (k := u.1-1) (v := c) (b := 2) hu

theorem initial_step (hu : 0 < u.1) (c n) :
    Go (first u c n) (2*u.1) (present u c n 0) :=
  ((second_step hu c n).follow
    (bit_done (c := c) (n := n) (k := u.1-1) (v := c) (b := 1) hu)).recast (by omega)

theorem present_step (hu : j+1 < u.1) (c n) :
    Go (present u c n j) u.1 (present u c n (j+1)) := by
  have h := bit_done (c := c) (v := pop^[j] c) (b := 0) (k := u.1-1-j) (n := n)
    (by omega : 0 < u.1)
  have hl : 0 < u.1-(1+j) := by omega
  simpa only [present,next,hold,showWord,play,Sum.elim_inr,decide_eq_true_eq,
    lt_self_iff_false,ite_false,hl,ite_true,iterate_succ_apply',runBit,Nat.sub_sub,add_assoc] using h

theorem present_at (hj : j < u.1) (c n) :
    Go (first u c n) ((2+j)*u.1) (present u c n j) := by
  induction j with
  | zero => exact initial_step hj c n
  | succ j ih =>
    rw [← add_assoc,add_mul,one_mul]
    exact (ih (by omega)).follow (present_step hj c n)

def width (s : ℕ) := (s+2)*s

theorem complete (hu : 0 < u.1) (c n) : Go (first u c n) (width u.1) (after u c n) := by
  have hl := present_at (u := u) (j := u.1-1) (by omega) c n
  have ht := bit_done (c := c) (v := pop^[u.1-1] c) (b := 0) (k := u.1-1-(u.1-1)) (n := n) hu
  have he : (2+(u.1-1))*u.1+u.1 = width u.1 := by
    rw [← Nat.succ_mul,width]
    congr 1;omega
  have hv := (hl.follow ht).recast he
  rw [Nat.sub_self] at hv
  exact hv

def symbolAt (c : Analog) (i : ℕ) :=
  if i = 0 then clip 1 else if i = 1 then clip 0 else head (pop^[i-2] c)

theorem visible (hi : i < u.1+2) (hj : j < u.1) (c n) :
    outputs (next^[i*u.1+j] (first u c n)) = duplex (symbolAt c i) := by
  cases i with
  | zero =>
    rw [zero_mul,zero_add]
    exact bit_visible (n := n) (c := c) (v := c) (b := 2) (k := u.1-1) hj
  | succ i =>
    cases i with
    | zero =>
      rw [zero_add,one_mul,(second_step (by omega : 0 < u.1) c n).later]
      exact bit_visible (n := n) (c := c) (v := c) (b := 1) (k := u.1-1) hj
    | succ i =>
      rw [show i+1+1 = 2+i by omega,(present_at (j := i) (by omega : i < u.1) c n).later]
      have ht := bit_visible (n := n) (c := c) (v := pop^[i] c) (b := 0) (k := u.1-1-i) hj
      simpa [present,digit,symbolAt,add_comm] using ht

end Timer
end Competing.Calendar.Machine
