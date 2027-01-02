module
public import Solutions.Compiler.Tracks

/-! Finite blocks with disjoint instruction keys. The inverse serialization
proof includes the guards on row count, fields, duplicates and the final suffix. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block

def legal (a : Instruction) : Prop :=
  a.scanned < 4 ∧ a.write < 4 ∧ a.direction < 3 ∧ a.emit < 3

def separate (a b : Instruction) := a.state ≠ b.state ∨ a.scanned ≠ b.scanned

structure Span (s n : ℕ) (t : Table) : Prop where
  size : n ≤ t.length
  bounds : ∀ a ∈ t, s ≤ a.state ∧ a.state < s+n
  valid : ∀ a ∈ t, legal a
  keys : t.Pairwise separate

variable {s n m : ℕ} {t u : Table}

theorem Span.append (ht : Span s n t) (hu : Span (s+n) m u) :
    Span s (n+m) (t ++ u) := by
  refine ⟨by rw [List.length_append];exact Nat.add_le_add ht.size hu.size,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · have := ht.bounds a h;omega
    have := hu.bounds a h;omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (ht.valid a) (hu.valid a)
  · rw [List.pairwise_append]
    exact ⟨ht.keys,hu.keys,fun a ha b hb => Or.inl
      (ne_of_lt ((ht.bounds a ha).2.trans_le (hu.bounds b hb).1))⟩

theorem Span.nil (s : ℕ) : Span s 0 [] := ⟨le_rfl,by simp,by simp,by simp⟩

def lookup (a : Instruction) (r : Instruction) :=
  r.state == a.state && r.scanned == a.scanned

theorem find_row {r : Instruction} (hk : t.Pairwise separate) (hr : r ∈ t) :
    t.find? (lookup r) = some r := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨hd,hk⟩ := List.pairwise_cons.mp hk
    rcases List.mem_cons.mp hr with he|hr
    · subst r; simp [lookup]
    · have hn : lookup r a = false := by
        rcases hd r hr with h|h <;> simp [lookup,h]
      simpa only [List.find?_cons,hn,Bool.cond_false] using ih hk hr

def serialize (r : Instruction) : Bits :=
  frame r.state ++ frame r.scanned ++ frame r.write ++ frame r.direction ++
  frame r.next ++ frame r.emit

def pack (t : Table) := frame t.length ++ t.flatMap serialize
def index (t : Table) := numeral (true :: pack t)

theorem length_table (t : Table) : t.length ≤ (t.flatMap serialize).length := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    have h : 0 < (serialize a).length := by simp [serialize,frame]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem index_gt (t : Table) : t.length < index t :=
  (length_table t).trans_lt ((show (t.flatMap serialize).length ≤ (pack t).length by rw [pack,List.length_append];omega).trans_lt (leading (pack t)).2.2)

theorem read_row {r : Instruction} (h : legal r) (w : Bits) :
    readRow (serialize r ++ w) = some (r,w) := by
  rcases r with ⟨s,a,b,d,e,o⟩
  obtain ⟨ha,hb,hd,ho⟩ := h
  simp only at ha hb hd ho
  simp [serialize,List.append_assoc,readRow,read_frame,guard,ha,hb,hd,ho]

theorem read_rows (hl : ∀ a ∈ t, legal a) (hk : t.Pairwise separate) :
    rows t.length (t.flatMap serialize) = some t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨hd,hk⟩ := List.pairwise_cons.mp hk
    have he := ih (fun b hb => hl b (by simp [hb])) hk
    have hn : ∀ x ∈ t, a.state = x.state → ¬a.scanned = x.scanned := by
      intro b hb
      rcases hd b hb with h|h <;> simp [h]
    simp [rows,read_row (hl a (by simp)),he,guard]
    rw [ite_eq_left hn];rfl

theorem decode_index (h : Span s n t) : decode (index t) = t := by
  have hp := (leading (pack t)).1
  unfold decode index
  rw [ite_eq_right hp.ne',bits_numeral,List.tail_cons]
  unfold pack
  rw [read_frame]
  simp only [length_table t,ite_true,read_rows h.valid h.keys,Option.getD_some]

def row (s : ℕ) (w : Symbol → Symbol) (d : Fin 3) (e : Symbol → ℕ) (o : Fin 3)
    (a : Symbol) : Instruction := ⟨s,a,w a,d,e a,o⟩

def page (s : ℕ) (w : Symbol → Symbol) (d : Fin 3) (e : Symbol → ℕ) (o : Fin 3) :
    Table :=
  let r := row s w d e o
  [r 0,r 1,r 2,r 3]

theorem row_mem (s w d e o a) : row s w d e o a ∈ page s w d e o := by
  fin_cases a <;> simp [page]

theorem page_span (s w d e o) : Span s 1 (page s w d e o) := by
  refine ⟨by simp [page],?_,?_,?_⟩
  · simp [page,row]
  · have h (a : Symbol) : legal (row s w d e o a) :=
      ⟨a.isLt,(w a).isLt,d.isLt,o.isLt⟩
    simp [page,h]
  simp [page,separate,row]

end Competing.Tape.Block
