module
public import Solutions.Compiler.Stream

/-! Structured counter code. Every loop tests its own register, decrements
it when positive, executes its body, and repeats. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Counter

abbrev Store := ℕ → ℕ
def set (x : Store) (i n : ℕ) : Store := Function.update x i n
def up (x : Store) (i : ℕ) := set x i (x i+1)
def down (x : Store) (i : ℕ) := set x i (x i-1)

@[simp] theorem get_set (x : Store) (i n : ℕ) : set x i n i = n := Function.update_self _ _ _
theorem get_diff (x : Store) {i j : ℕ} (h : j ≠ i) (n : ℕ) :
    set x i n j = x j := Function.update_of_ne h _ _

inductive Cmd
  | idle
  | add (i : ℕ)
  | sub (i : ℕ)
  | print (b : Bool)
  | seq (p q : Cmd)
  | test (i : ℕ) (p q : Cmd)
  | count (i : ℕ) (p : Cmd)

scoped infixr:60 " ;; " => Cmd.seq
open Cmd

inductive Run : Cmd → Store → Store → Bits → Prop
  | idle (x) : Run .idle x x []
  | add (x i) : Run (.add i) x (up x i) []
  | sub (x i) (h : x i ≠ 0) : Run (.sub i) x (down x i) []
  | print (x b) : Run (.print b) x x [b]
  | seq {p q x y z u v} : Run p x y u → Run q y z v → Run (p ;; q) x z (u ++ v)
  | zero {i p q x y u} : x i = 0 → Run p x y u → Run (.test i p q) x y u
  | pos {i p q x y u} : x i ≠ 0 → Run q x y u → Run (.test i p q) x y u
  | stop {i p x} : x i = 0 → Run (.count i p) x x []
  | loop {i p x y z u v} : x i ≠ 0 → Run p (down x i) y u → Run (.count i p) y z v →
      Run (.count i p) x z (u ++ v)

variable {x y z : Store} {i j k d : ℕ}

def Same (d : ℕ) (x y : Store) : Prop := ∀ i < d, y i = x i
theorem Same.trans (h : Same d x y) (g : Same d y z) : Same d x z :=
  fun i hi => (g i hi).trans (h i hi)
theorem Same.cut (h : Same d x y) (hle : k ≤ d) : Same k x y :=
  fun _ hi => h _ (hi.trans_le hle)
theorem Same.set (x : Store) (d v : ℕ) : Same d x (Counter.set x d v) :=
  fun _ hi => get_diff x hi.ne _

def erase (i : ℕ) := count i idle

theorem erase_run (i : ℕ) (x : Store) : Run (erase i) x (set x i 0) [] := by
  generalize h : x i = n
  induction n generalizing x with
  | zero =>
    rw [show set x i 0 = x by rw [← h]; exact Function.update_eq_self _ _]
    exact .stop h
  | succ n ih =>
    have hr := ih (down x i) (by simp [down,h])
    rw [show set (down x i) i 0 = set x i 0 from Function.update_idem _ _ _] at hr
    exact .loop (by omega) (.idle _) hr

def pump (i j k : ℕ) := count i (add j ;; add k)

theorem pump_run (x : Store) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ y, Run (pump i j k) x y [] ∧ y i = 0 ∧ y j = x j + x i ∧ y k = x k + x i ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → y l = x l := by
  generalize hx : x i = n
  induction n generalizing x with
  | zero => exact ⟨x,.stop hx,hx,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let y := up (up (down x i) j) k
    have hi : y i = n := by
      simp only [y,up,down,get_diff _ hik,get_diff _ hij,get_set,hx,Nat.add_sub_cancel]
    have hj : y j = x j + 1 := by
      simp only [y,up,down,get_diff _ hjk,get_set,get_diff _ hij.symm]
    have hk : y k = x k + 1 := by
      simp only [y,up,down,get_set,get_diff _ hjk.symm,get_diff _ hik.symm]
    obtain ⟨z,hz,zi,zj,zk,ho⟩ := ih y hi
    refine ⟨z,.loop (by omega) (.seq (.add _ _) (.add _ _)) hz,zi,
      by omega,by omega,fun l li lj lk => ?_⟩
    rw [ho _ li lj lk]
    simp only [y,up,down,get_diff _ li,get_diff _ lj,get_diff _ lk]

/-- Fresh scratch registers k and k+1. The source may be below the
destination or above it. The source is restored. -/
def copy (i j k : ℕ) := erase j ;; erase k ;; pump i j k ;; pump k i (k+1)

theorem copy_safe (x : Store) (hij : i ≠ j) (hi : i < k) (hj : j < k) :
    ∃ y, Run (copy i j k) x y [] ∧ (∀ l < k, l ≠ j → y l = x l) ∧ y j = x i := by
  let v := set (set x j 0) k 0
  obtain ⟨u,hu,ui,uj,uk,uo⟩ := pump_run v hij hi.ne hj.ne
  obtain ⟨y,hy,_,yi,_,yo⟩ := pump_run u hi.ne' (Nat.lt_succ_self k).ne
    (by omega : i ≠ k+1)
  have hv : v i = x i := by simp only [v,get_diff _ hi.ne,get_diff _ hij]
  have hk : v k = 0 := by simp [v]
  have h : y i = x i := by omega
  refine ⟨y,.seq (erase_run j _) (.seq (erase_run k _) (.seq hu hy)),?_,?_⟩
  · intro l hl hlj
    by_cases he : l = i
    · exact he.symm ▸ h
    rw [yo _ (by omega) he (by omega),uo _ he hlj (by omega)]
    exact (get_diff _ (by omega : l ≠ k) _).trans (get_diff _ hlj _)
  rw [yo _ hj.ne hij.symm (by omega),uj,hv]
  simp only [v,get_diff _ hj.ne,get_set,zero_add]

theorem copy_run (x : Store) (hij : i ≠ j) (hi : i < k) (hj : j < k) :
    ∃ y, Run (copy i j k) x y [] ∧ Same j x y ∧ y j = x i := by
  obtain ⟨y,hr,hs,hy⟩ := copy_safe x hij hi hj
  exact ⟨y,hr,fun _ hl => hs _ (hl.trans hj) hl.ne,hy⟩

end Competing.Tape.Counter
