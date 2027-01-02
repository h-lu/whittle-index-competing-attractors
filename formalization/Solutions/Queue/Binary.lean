module
public import Candidates.Coding
public import Solutions.Algorithms.Uniform

/-! Binary arithmetic and the actual self-delimiting tape fields. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape
open Alg

def raw (n : ℕ) : Bits := ((Nat.digits 2 n).reverse.map (· == 1))

@[simp] theorem raw_zero : raw 0 = [] := by simp [raw]
theorem raw_pos {n : ℕ} (hn : 0 < n) :
    raw n = raw (n/2) ++ [n%2 == 1] := by
  unfold raw
  rw [Nat.digits_def' (by decide : 1 < 2) hn]
  simp

theorem bits_pos {n : ℕ} (hn : 0 < n) : bits n = raw n :=
  ite_eq_right hn.ne'

theorem bits_len (n : ℕ) : 0 < (bits n).length := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,bits]
  rw [bits_pos h,raw_pos h]
  simp

theorem numeral_push (w : Bits) (b : Bool) :
    numeral (w ++ [b]) = 2*numeral w + b.toNat := by
  simp [numeral]

@[simp] theorem numeral_raw (n : ℕ) : numeral (raw n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with h|h
    · subst n; rfl
    rw [raw_pos h,numeral_push,ih _ (by omega)]
    rcases (by omega : n%2 = 0 ∨ n%2 = 1) with he|he <;> rw [he] <;> simp <;> omega

@[simp] theorem numeral_bits (n : ℕ) : numeral (bits n) = n := by
  rcases n.eq_zero_or_pos with h|h
  · subst n; rfl
  rw [bits_pos h,numeral_raw]

theorem leading (w : Bits) :
    0 < numeral (true :: w) ∧ raw (numeral (true :: w)) = true :: w ∧
      w.length < numeral (true :: w) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [← List.cons_append,numeral_push,List.length_append,List.length_singleton]
    have hp : 0 < 2*numeral (true :: w) + b.toNat := by omega
    refine ⟨hp,?_,by omega⟩
    rw [raw_pos hp,show (2*numeral (true :: w) + b.toNat)/2 = numeral (true :: w) by
      cases b <;> simp; omega,ih.2.1]
    cases b <;> simp

theorem bits_numeral (w : Bits) : bits (numeral (true :: w)) = true :: w := by
  rw [bits_pos (leading w).1, (leading w).2.1]

theorem take_ones (w : Bits) (k : ℕ) :
    ((List.replicate k true ++ false :: w).takeWhile id).length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

theorem read_frame (n : ℕ) (w : Bits) : readNat (frame n ++ w) = some (n,w) := by
  let k := (bits n).length
  have hlen := bits_len n
  have h : 2*k + 1 = (frame n).length := by simp [frame,k]; omega
  have hd : (frame n ++ w).drop (k+1) = bits n ++ w := by
    unfold frame
    rw [List.append_assoc,List.cons_append,List.drop_append]; simp [k]
  have ht : ((frame n ++ w).takeWhile id).length = k := by
    simp only [frame,List.append_assoc,List.cons_append,take_ones,k]
  unfold readNat
  simp only [ht,hd,h,List.drop_left]
  simp [guard,k,hlen]

theorem readNat_append {w v : Bits} {n : ℕ} (h : readNat w = some (n,v)) (z : Bits) :
    readNat (w ++ z) = some (n,v ++ z) := by
  simp [readNat,guard,Option.bind_eq_some_iff] at h ⊢
  generalize hk : (w.takeWhile id).length = k at h
  rw [List.takeWhile_append, ite_eq_right (show (w.takeWhile id).length ≠ w.length by omega),
    hk, List.drop_append_of_le_length (show k + 1 ≤ w.length by omega),
    List.take_append_of_le_length (by simp; omega),
    List.drop_append_of_le_length (show 2*k+1 ≤ w.length by omega)]
  exact ⟨⟨h.1.1,by omega⟩,h.2.1,h.2.2.1,congrArg (· ++ z) h.2.2.2⟩

theorem target_info {w v : Bits} {q : ℚ} (h : readTarget w = some (q,v)) :
    q ∈ Set.Icc (0:ℚ) 1 ∧ ∀ z : Bits, readTarget (w ++ z) = some (q,v ++ z) := by
  simp [readTarget,guard,Option.bind_eq_some_iff] at h
  obtain ⟨a,w',ha,b,hb,⟨hp,hle⟩,rfl⟩ := h
  refine ⟨⟨by positivity,(div_le_one (by positivity)).2 (by exact_mod_cast hle)⟩,fun z => ?_⟩
  simp [readTarget,guard,readNat_append ha,readNat_append hb,hp,hle]

theorem parse_bound {w : Bits} {n : ℕ} {v : ℚ} (h : v ∈ parse n w) :
    v ∈ Set.Icc (0:ℚ) 1 := by
  induction n generalizing w with
  | zero => simp [parse] at h
  | succ n ih =>
    rw [parse] at h
    split at h
    · contradiction
    · rename_i u v' ht
      rcases List.mem_cons.mp h with rfl|hm
      · exact (target_info ht).1
      exact ih hm

theorem parse_prefix {n m : ℕ} {w z : Bits} (hn : n ≤ m) (hw : w <+: z) :
    parse n w <+: parse m z := by
  obtain ⟨u,rfl⟩ := hw
  induction n generalizing m w with
  | zero => simp [parse]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [parse,parse]
      cases h : readTarget w with
      | none => simp
      | some v =>
        obtain ⟨q,v⟩ := v
        rw [(target_info h).2 u]
        exact List.cons_prefix_cons.mpr ⟨rfl,ih (by omega)⟩

theorem step_prefix (T : Table) (x : Config) : x.output <+: (step T x).output := by
  unfold step
  split
  · exact List.prefix_rfl
  · dsimp
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

theorem run_prefix {s t : ℕ} (T : Table) (x : Config) (h : s ≤ t) :
    (run T x s).output <+: (run T x t).output := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih => exact ih.trans (step_prefix _ _)

theorem complete_prefix {s t : ℕ} (e : ℕ) (h : s ≤ t) : complete e s <+: complete e t :=
  parse_prefix (run_prefix _ _ h).length_le (run_prefix _ _ h)

theorem complete_keep {s t e j : ℕ} {q : ℚ} (h : s ≤ t)
    (hv : (complete e s)[j]? = some q) : (complete e t)[j]? = some q := by
  obtain ⟨u,hu⟩ := complete_prefix e h
  rw [← hu,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).choose,hv]

theorem complete_bound {s e j : ℕ} {q : ℚ} (hv : (complete e s)[j]? = some q) :
    q ∈ Set.Icc (0:ℚ) 1 := parse_bound (List.mem_of_getElem? hv)

end Competing.Tape
