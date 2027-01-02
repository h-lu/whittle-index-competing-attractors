module
public import Solutions.Compiler.Assembler

/-! Refinement of an anchored half tape into the two finite lists in
the frozen configuration, allowing implicit blank tails at any time. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block

def Reach (t : Table) (a b : Config) := ∃ k, run t a k = b

variable {t : Table} {a b c : Config} {i s k : ℕ} {x : Memory} {u : Bits}

theorem Reach.refl (t : Table) (a : Config) : Reach t a a := ⟨0,rfl⟩
theorem Reach.one (t : Table) (a : Config) : Reach t a (step t a) := ⟨1,rfl⟩

theorem Reach.trans (h : Reach t a b) (g : Reach t b c) : Reach t a c := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := g
  refine ⟨n+m,?_⟩
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (step t) ih

theorem head_d (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl
theorem tail_d (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i+1) 0 := by
  cases l <;> simp [List.getD]

structure Fits (a : Config) (s : ℕ) (x : Memory) (i : ℕ) (u : Bits) : Prop where
  state : a.state = s
  left : ∀ k, a.left.getD k 0 = x (i+1+k)
  right : ∀ k ≤ i, a.right.getD k 0 = x (i-k)
  output : a.output = u

theorem Fits.scan (h : Fits a s x i u) : a.right.headD 0 = (x i).val :=
  (head_d _).trans (h.right 0 (Nat.zero_le i))

theorem use_page {w d e o} (hk : t.Pairwise separate)
    (ht : page s w d e o ⊆ t) (h : Fits a s x i u) :
    step t a = move a (row s w d e o (x i)) := by
  have h' := find_row hk (ht (row_mem _ _ _ _ _ (x i)))
  unfold step
  rw [h.state,h.scan]
  change t.find? (fun r => r.state == s && r.scanned == (x i).val) = _ at h'
  rw [h'];rfl

theorem Fits.stay (h : Fits a s x i u) (e : Symbol → ℕ) (o : Fin 3) :
    Fits (move a (row s id 1 e o (x i))) (e (x i)) x i (u ++ emitted o) := by
  refine ⟨rfl,h.left,?_,?_⟩
  · intro k hk
    change ((x i).val :: a.right.tail).getD k 0 = _
    cases k with
    | zero => rfl
    | succ k => rw [List.getD_cons_succ,tail_d,h.right _ hk]
  · change (if o.val = 0 then a.output else a.output ++ [o.val == 2]) = _
    rw [h.output,emitted]
    split <;> simp

theorem Fits.out (h : Fits a s x i u) (e : ℕ) :
    Fits (move a (row s id 0 (fun _ => e) 0 (x i))) e x (i+1) u := by
  refine ⟨rfl,?_,?_,h.output⟩
  · intro k
    change a.left.tail.getD k 0 = _
    rw [tail_d,h.left,show i+1+(k+1) = i+1+1+k by omega]
  intro k hk
  change (a.left.headD 0 :: (x i).val :: a.right.tail).getD k 0 = _
  match k with
  | 0 => rw [List.getD_cons_zero,head_d,h.left];rfl
  | 1 => simp
  | k+2 =>
    rw [List.getD_cons_succ,List.getD_cons_succ,tail_d,h.right _ (by omega),
      show i+1-(k+2) = i-(k+1) by omega]

theorem Fits.back (h : Fits a s x (i+1) u) (e : ℕ) :
    Fits (move a (row s id 2 (fun _ => e) 0 (x (i+1)))) e x i u := by
  refine ⟨rfl,?_,?_,h.output⟩
  · intro k
    change ((x (i+1)).val :: a.left).getD k 0 = _
    cases k with
    | zero => rfl
    | succ k => rw [List.getD_cons_succ,h.left,show i+1+(k+1) = i+1+1+k by omega]
  intro k hk
  change a.right.tail.getD k 0 = _
  rw [tail_d,h.right _ (by omega),show i+1-(k+1) = i-k by omega]

theorem Fits.put (h : Fits a s x i u) (e : ℕ) (v : Symbol) :
    Fits (move a (row s (fun _ => v) 1 (fun _ => e) 0 (x i))) e
      (Function.update x i v) i u := by
  refine ⟨rfl,?_,?_,h.output⟩
  · intro k
    rw [Function.update_of_ne (show i+1+k ≠ i by omega)]
    exact h.left k
  intro k hk
  change (v.val :: a.right.tail).getD k 0 = _
  cases k with
  | zero => simp
  | succ k =>
    rw [List.getD_cons_succ,tail_d,h.right _ hk,
      Function.update_of_ne (show i-(k+1) ≠ i by omega)]

theorem Fits.jump {p q f} (h : Fits a s x i u) (hk : t.Pairwise separate)
    (ht : jump s f p q ⊆ t) :
    Fits (step t a) (if f (x i) then p else q) x i u := by
  rw [use_page hk ht h]
  simpa only [emitted,Fin.val_zero,ite_true,List.append_nil] using
    h.stay (fun z => if f z then p else q) 0

end Competing.Tape.Block
