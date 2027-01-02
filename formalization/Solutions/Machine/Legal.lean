module
public import Solutions.Machine.Load

/-! Invariants of the literal bit-emitting interpreter. All reachable
symbols and instruction keys fit the finite tracks, including for
invalid codes and missing rows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Competing.Tape Competing.Alg

variable {e k : ℕ} {T : Tape.Table} {w : Bits} {r : Instruction} {u : Bits}

theorem write_lt (h : readRow w = some (r,u)) : r.write < 4 := by
  simp [readRow,guard,Option.bind_eq_some_iff] at h
  obtain ⟨s,w₁,_,a,w₂,_,b,w₃,_,d,w₄,_,t,w₅,_,o,_,hs,rfl⟩ := h
  exact hs.2.1

theorem rows_lt (h : Tape.rows k w = some T) (hr : r ∈ T) : r.write < 4 := by
  induction k generalizing w T with
  | zero => rw [Tape.rows] at h;split at h <;> simp_all
  | succ k ih =>
    rw [Tape.rows] at h
    cases he : readRow w with
    | none => simp [he] at h
    | some p =>
      cases ht : Tape.rows k p.2 with
      | none => simp [he,ht] at h
      | some l =>
        simp [he,ht,guard,Option.bind_eq_some_iff] at h
        obtain ⟨_,rfl⟩ := h
        rcases List.mem_cons.mp hr with h|h
        · rw [h];exact write_lt he
        exact ih ht h

theorem decoded_lt (h : r ∈ decode e) : r.write < 4 := by
  unfold decode at h
  split at h
  · contradiction
  split at h
  · contradiction
  next k w _ =>
    split at h
    · cases hz : Tape.rows k w with
      | none => simp [hz] at h
      | some l => simp only [hz,Option.getD_some] at h;exact rows_lt hz h
    contradiction

def valid (w : List ℕ) := ∀ a ∈ w, a < 4
theorem valid.head {w} (h : valid w) : w.headD 0 < 4 := by
  cases w
  · decide
  exact h _ List.mem_cons_self

theorem valid.tail {w} (h : valid w) : valid w.tail :=
  fun _ ha => h _ (List.mem_of_mem_tail ha)

theorem valid.push {w a} (h : valid w) (ha : a < 4) : valid (a::w) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h'
  · exact ha
  exact h _ h'

structure Good (e k : ℕ) (x : Tape.Config) : Prop where
  state : x.state ∈ states e
  left : valid x.left
  right : valid x.right
  length : x.output.length ≤ k

theorem Good.advance {x} (h : Good e k x) : Good e (k+1) (step (decode e) x) := by
  unfold step
  split
  · exact ⟨h.state,h.left,h.right,h.length.trans (Nat.le_succ _)⟩
  next r hr =>
    have ha := List.mem_of_find?_eq_some hr
    have hw := decoded_lt ha
    have hs : r.next ∈ states e :=
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    have ho : (if r.emit = 0 then x.output else x.output ++ [r.emit == 2]).length ≤ k+1 := by
      split
      · exact h.length.trans (Nat.le_succ _)
      simpa using Nat.add_le_add_right h.length 1
    cases r.direction with
    | zero => exact ⟨hs,h.left.tail,(h.right.tail.push hw).push h.left.head,ho⟩
    | succ n =>
      cases n
      · exact ⟨hs,h.left,h.right.tail.push hw,ho⟩
      exact ⟨hs,h.left.push hw,h.right.tail,ho⟩

def execute (e k) := run (decode e) (start e) k

theorem proper (e k) : Good e k (execute e k) := by
  induction k with
  | zero =>
    refine ⟨Finset.mem_insert_self ..,by simp [valid,execute,run,start],?_,le_rfl⟩
    intro a ha
    change a ∈ ((Tape.bits e).map fun b => 1+b.toNat) ++ [3] at ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    rw [List.mem_singleton.mp ha];decide
  | succ k ih => exact ih.advance

end Competing.Calendar.Machine
