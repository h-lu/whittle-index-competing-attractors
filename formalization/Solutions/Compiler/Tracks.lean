module
public import Solutions.Compiler.Counter

/-! Anchor 3 and interleaved unary counter tracks on the initially
blank left half of the tape. Moving out means moving physically left. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block
open Counter (Store)

abbrev Symbol := Fin 4
abbrev Memory := ℕ → Symbol

inductive Code
  | idle
  | out
  | back
  | put (a : Symbol)
  | emit (b : Bool)
  | seq (p q : Code)
  | branch (f : Symbol → Bool) (p q : Code)
  | loop (f : Symbol → Bool) (p : Code)

scoped infixr:60 " >>ₜ " => Code.seq
open Code

inductive Does : Code → Memory → ℕ → Memory → ℕ → Bits → Prop
  | idle (x i) : Does .idle x i x i []
  | out (x i) : Does .out x i x (i+1) []
  | back (x i) : Does .back x (i+1) x i []
  | put (x i a) : Does (.put a) x i (Function.update x i a) i []
  | emit (x i b) : Does (.emit b) x i x i [b]
  | seq {p q x y z i j k u v} :
      Does p x i y j u → Does q y j z k v → Does (p >>ₜ q) x i z k (u ++ v)
  | yes {p q x y i j u f} : f (x i) = true → Does p x i y j u → Does (.branch f p q) x i y j u
  | no {p q x y i j u f} : f (x i) = false → Does q x i y j u → Does (.branch f p q) x i y j u
  | stop {x i f p} : f (x i) = false → Does (.loop f p) x i x i []
  | more {p f x y z i j k u v} :
      f (x i) = true → Does p x i y j u → Does (.loop f p) y j z k v →
      Does (.loop f p) x i z k (u ++ v)

def go : ℕ → Code
  | 0 => idle
  | n+1 => out >>ₜ go n

def rev : ℕ → Code
  | 0 => idle
  | n+1 => back >>ₜ rev n

theorem go_ok (x : Memory) (i n : ℕ) : Does (go n) x i x (i+n) [] := by
  induction n generalizing i with
  | zero => exact .idle _ _
  | succ n ih =>
    rw [show i+n.succ = (i+1)+n by omega]
    exact .seq (.out _ _) (ih _)

theorem rev_ok (x : Memory) (i n : ℕ) : Does (rev n) x (i+n) x i [] := by
  induction n with
  | zero => exact .idle _ _
  | succ n ih => exact .seq (.back _ _) ih

def mem (m : ℕ) (x : Store) : Memory
  | 0 => 3
  | n+1 => if n / m < x (n % m) then 1 else 0

def slot (m i n : ℕ) := i + m*n + 1

variable {m i j : ℕ} {x y : Store}

theorem at_slot (hi : i < m) (x : Store) (n : ℕ) :
    mem m x (slot m i n) = if n < x i then 1 else 0 := by
  simp [mem,slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by omega : 0 < m),Nat.div_eq_of_lt hi]

theorem write_more (hi : i < m) (x : Store) :
    Function.update (mem m x) (slot m i (x i)) 1 = mem m (Counter.up x i) := by
  funext k
  by_cases he : k = slot m i (x i)
  · rw [he,Function.update_self,at_slot hi]
    simp [Counter.up]
  rw [Function.update_of_ne he]
  cases k with
  | zero => rfl
  | succ k =>
    rw [mem,mem]
    by_cases hk : k % m = i
    · have hd : k/m ≠ x i := by
        intro h
        apply he
        rw [slot,← h,← hk,Nat.mod_add_div]
      rw [hk,show Counter.up x i i = x i+1 from Counter.get_set _ _ _]
      split <;> split <;> first | rfl | omega
    rw [show Counter.up x i (k%m) = x (k%m) from Counter.get_diff _ hk _]

theorem write_less (hi : i < m) (hx : x i ≠ 0) :
    Function.update (mem m x) (slot m i (x i-1)) 0 = mem m (Counter.down x i) := by
  have h : Counter.up (Counter.down x i) i = x := by
    unfold Counter.up Counter.down Counter.set
    rw [Function.update_self,Function.update_idem,Nat.sub_add_cancel (by omega),
      Function.update_eq_self]
  have e := write_more hi (Counter.down x i)
  rw [h,show Counter.down x i i = x i - 1 from Counter.get_set _ _ _] at e
  rw [← e,Function.update_idem]
  conv => rhs; rw [← Function.update_eq_self (slot m i (x i-1)) (mem m (Counter.down x i))]
  rw [at_slot hi,show Counter.down x i i = x i - 1 from Counter.get_set _ _ _,ite_eq_right
    (lt_irrefl _)]

def home := loop (· != 3) back
def seek (m : ℕ) := loop (· == 1) (go m)

theorem home_ok (m : ℕ) (x : Store) (k : ℕ) : Does home (mem m x) k (mem m x) 0 [] := by
  induction k with
  | zero => exact .stop rfl
  | succ k ih =>
    refine .more ?_ (.back _ _) ih
    rw [mem]
    split <;> rfl

theorem seek_ok (hi : i < m) (x : Store) (n : ℕ) (hn : n ≤ x i) :
    Does (seek m) (mem m x) (slot m i n) (mem m x) (slot m i (x i)) [] := by
  induction hn using Nat.decreasingInduction with
  | self => exact .stop (by simp [at_slot hi])
  | of_succ n hn ih =>
    have e : slot m i n + m = slot m i (n+1) := by unfold slot;rw [Nat.mul_succ];omega
    refine .more (by simp [at_slot hi,hn]) (go_ok _ _ m) ?_
    rw [e]
    exact ih

def startAt (m i : ℕ) := go (slot m i 0)
theorem start_ok (m i : ℕ) (x : Store) :
    Does (startAt m i) (mem m x) 0 (mem m x) (slot m i 0) [] := by
  simpa only [startAt,zero_add] using go_ok (mem m x) 0 (slot m i 0)

def add (m i : ℕ) := startAt m i >>ₜ seek m >>ₜ put 1 >>ₜ home
def sub (m i : ℕ) := startAt m i >>ₜ seek m >>ₜ rev m >>ₜ put 0 >>ₜ home

theorem add_ok (hi : i < m) (x : Store) :
    Does (add m i) (mem m x) 0 (mem m (Counter.up x i)) 0 [] := by
  refine .seq (start_ok _ _ _) (.seq (seek_ok hi _ _ (Nat.zero_le _))
    (.seq (.put _ _ _) ?_))
  rw [write_more hi]
  exact home_ok _ _ _

theorem sub_ok (hi : i < m) (hx : x i ≠ 0) :
    Does (sub m i) (mem m x) 0 (mem m (Counter.down x i)) 0 [] := by
  have e : slot m i (x i - 1) + m = slot m i (x i) := by
    unfold slot
    rw [Nat.mul_sub,Nat.mul_one]
    have h : m ≤ m*x i := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine .seq (start_ok _ _ _) (.seq (seek_ok hi _ _ (Nat.zero_le _)) ?_)
  rw [← e]
  refine .seq (rev_ok _ _ _) (.seq (.put _ _ _) ?_)
  rw [write_less hi hx]
  exact home_ok _ _ _

open Counter (Cmd Run)

def capacity : Cmd → ℕ
  | .idle | .print _ => 0
  | .add i | .sub i => i+1
  | .seq p q => max (capacity p) (capacity q)
  | .test i p q => max (i+1) (max (capacity p) (capacity q))
  | .count i p => max (i+1) (capacity p)

def repeatCode (m i : ℕ) (p : Code) :=
  loop (· == 1) (home >>ₜ sub m i >>ₜ p >>ₜ startAt m i)

def lower (m : ℕ) : Cmd → Code
  | .idle => idle
  | .add i => add m i
  | .sub i => sub m i
  | .print b => emit b
  | .seq p q => lower m p >>ₜ lower m q
  | .test i p q =>
    startAt m i >>ₜ branch (· == 0) (home >>ₜ lower m p) (home >>ₜ lower m q)
  | .count i p => startAt m i >>ₜ repeatCode m i (lower m p) >>ₜ home

def models (m : ℕ) (p : Cmd) :=
  ∀ {x y w}, Run p x y w → Does (lower m p) (mem m x) 0 (mem m y) 0 w

theorem repeat_ok {p : Cmd} {w : Bits} (hi : i < m) (hp : models m p)
    (h : Run (.count i p) x y w) :
    Does (repeatCode m i (lower m p)) (mem m x) (slot m i 0) (mem m y) (slot m i 0) w := by
  generalize he : Cmd.count i p = q at h
  induction h with
  | stop hx =>
    cases he
    exact .stop (by simp [at_slot hi,hx])
  | @loop j q x y z u v hx hr _ _ ih =>
    cases he
    have hbody := Does.seq (home_ok m x (slot m i 0)) (.seq (sub_ok hi hx)
      (.seq (hp hr) (start_ok m i y)))
    simp only [List.nil_append,List.append_nil] at hbody
    exact .more (by simp [at_slot hi,Nat.pos_of_ne_zero hx]) hbody (ih rfl)
  | _ => cases he

theorem lower_ok (p : Cmd) (hm : capacity p ≤ m) : models m p := by
  induction p with
  | idle =>
    intro _ _ _ hr
    cases hr
    exact .idle _ _
  | add i =>
    intro _ _ _ hr
    cases hr
    exact add_ok hm _
  | sub i =>
    intro _ _ _ hr
    cases hr with | sub _ _ hx => exact sub_ok hm hx
  | print b =>
    intro _ _ _ hr
    cases hr
    exact .emit _ _ _
  | seq p q hp hq =>
    rw [capacity,max_le_iff] at hm
    intro _ _ _ hr
    cases hr with
    | seq h1 h2 => exact .seq (hp hm.1 h1) (hq hm.2 h2)
  | test i p q hp hq =>
    rw [capacity,max_le_iff,max_le_iff] at hm
    intro x y w hr
    rw [lower]
    refine .seq (start_ok _ _ _) ?_
    cases hr with
    | zero hz hr =>
      exact .yes (by simp [at_slot hm.1,hz]) (.seq (home_ok _ _ _) (hp hm.2.1 hr))
    | pos hn hr =>
      exact .no (by simp [at_slot hm.1,Nat.pos_of_ne_zero hn])
        (.seq (home_ok _ _ _) (hq hm.2.2 hr))
  | count i p hp =>
    rw [capacity,max_le_iff] at hm
    intro x y w hr
    have h := Does.seq (start_ok m i x) (.seq (repeat_ok hm.1 (hp hm.2) hr)
      (home_ok m y (slot m i 0)))
    simpa only [lower,List.nil_append,List.append_nil] using h

end Competing.Tape.Block
