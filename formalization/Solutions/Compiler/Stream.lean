module
public import Solutions.Queue.Simulation

/-! A single primitive recursive transition on an encoded register.
The source index is data. A failed bounded run causes a retry with more
fuel, without emitting bits or moving to a later target. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape
open Alg Encodable Nat.Partrec.Code

def record (x : QCode) := frame x.1.toNat ++ frame (x.2+1)
def word (q : ℚ) := record (nameQ q)

theorem pr_record : Primrec record := by
  have p := PR.input (id : QCode → _)
  exact (((p.fst.map Alg.toNat).map pr_frame).append
    ((p.snd.nadd (.const 1)).map pr_frame)).direct

theorem word_length (q : ℚ) : 0 < (word q).length := by simp [word,record,frame]

theorem read_word {q : ℚ} (hq : q ∈ Set.Icc (0:ℚ) 1) (w : Bits) :
    readTarget (word q ++ w) = some (q,w) := by
  have hp := q.den_pos
  have hn := Rat.num_nonneg.mpr hq.1
  have hq' : (q.num.toNat:ℚ) / q.den = q := by
    rw [← Int.cast_natCast (R := ℚ),Int.toNat_of_nonneg hn,Rat.num_div_den]
  have he : q.num.toNat ≤ q.den := by
    have h := (div_le_one (show (0:ℚ) < q.den by positivity)).mp (hq'.le.trans hq.2)
    exact_mod_cast h
  simp [word,record,nameQ,Nat.sub_add_cancel hp,List.append_assoc,readTarget,
    read_frame,guard,hp,show q.num ≤ q.den by omega,hq']

abbrev Stream := Program × ℕ × ℕ × Bits
def blankStream : Stream := (.zero,0,0,[])
def advance (s : Stream) : Stream :=
  if s.2.2.2 = [] then
    match evaln s.2.2.1 s.1 (encode s.2.1) with
    | none => (s.1,s.2.1,s.2.2.1+1,[])
    | some q => (s.1,s.2.1+1,0,record ((Encodable.decode q).getD (0,0)))
  else (s.1,s.2.1,s.2.2.1,s.2.2.2.tail)

def signal (s : Stream) : ℕ :=
  if s.2.2.2 = [] then 0 else 1 + (s.2.2.2.headD false).toNat

theorem pr_advance : Primrec advance := by
  have p := PR.input (id : Stream → _)
  have a := p.fst
  have j := p.snd.fst
  have k := p.snd.snd.fst
  have w := p.snd.snd.snd
  have t := ((k.pair a).pair j.enc).map primrec_evaln
  have fail := a.pair (j.pair ((k.nadd (.const 1)).pair (.const ([] : Bits))))
  have q := PR.input (id : Stream × ℕ → _)
  have ok := q.fst.fst.pair ((q.fst.snd.fst.nadd (.const 1)).pair
    ((PR.const (0:ℕ)).pair ((q.snd.decode ((0,0):QCode)).map pr_record)))
  have h := prCase (f := fun (s : Stream) (r : ℕ) =>
    ((s.1,s.2.1+1,0,record ((Encodable.decode r).getD (0,0))) : Stream))
    t.direct fail.direct ok.direct
  refine (((w.eq (.const [])).ite (direct h) (a.pair (j.pair (k.pair
    (w.map Primrec.list_tail))))).direct).of_eq ?_
  intro s
  simp only [id,advance]
  split
  · cases evaln s.2.2.1 s.1 (encode s.2.1) <;> rfl
  rfl

theorem pr_signal : Primrec signal := by
  have w := (PR.input (id : Stream → _)).snd.snd.snd
  have b := ((w.map Primrec.list_head?).bin (.const false) Primrec.option_getD).map toDigit
  refine ((w.eq (.const [])).ite (.const 0) ((PR.const 1).nadd b)).direct.of_eq ?_
  simp [signal,List.headD_eq_head?_getD]

def update (r : ℕ) := encode (advance ((Encodable.decode r).getD blankStream))
def output (r : ℕ) := signal ((Encodable.decode r).getD blankStream)
def boot (p : Program) := encode ((p,0,0,[]) : Stream)

theorem pr_update : Primrec update :=
  (((PR.input (id : ℕ → _)).decode blankStream).map pr_advance).enc.direct
theorem pr_output : Primrec output :=
  (((PR.input (id : ℕ → _)).decode blankStream).map pr_signal).direct
theorem pr_boot : Primrec boot :=
  ((PR.input (id : Program → _)).pair (.const ((0,0,[]) : ℕ × ℕ × Bits))).enc.direct

def emitted (n : ℕ) : Bits := if n = 0 then [] else [n == 2]

inductive Trace : ℕ → ℕ → Bits → Prop
  | refl (x) : Trace x x []
  | step (x) : Trace x (update x) (emitted (output x))
  | trans {x y z u v} : Trace x y u → Trace y z v → Trace x z (u ++ v)

theorem stream_step (s : Stream) :
    Trace (encode s) (encode (advance s)) (emitted (signal s)) := by
  simpa [update,output] using Trace.step (encode s)

def source (p : Program) (n k : ℕ) (w : Bits) := encode ((p,n,k,w) : Stream)

theorem send_bits (p : Program) (n k : ℕ) (w : Bits) :
    Trace (source p n k w) (source p n k []) w := by
  induction w with
  | nil => exact Trace.refl _
  | cons b w ih =>
    have h : Trace (source p n k (b :: w)) (source p n k w) [b] := by
      have hb := stream_step (p,n,k,b :: w)
      cases b <;> exact hb
    exact h.trans ih

theorem send_word {p : Program} {n : ℕ} {q : ℚ} (hp : Prints p n (nameQ q)) :
    Trace (source p n 0 []) (source p (n+1) 0 []) (word q) := by
  classical
  have hex : ∃ k, encode (nameQ q) ∈ evaln k p (encode n) := evaln_complete.mp hp
  let m := Nat.find hex
  have hm : encode (nameQ q) ∈ evaln m p (encode n) := Nat.find_spec hex
  have reach (k : ℕ) (hk : k ≤ m) : Trace (source p n 0 []) (source p n k []) [] := by
    induction k with
    | zero => exact Trace.refl _
    | succ k ih =>
      have he : evaln k p (encode n) = none := by
        cases ht : evaln k p (encode n) with
        | none => rfl
        | some r =>
          have heq : r = encode (nameQ q) := Part.mem_unique (evaln_complete.mpr ⟨k,ht⟩) hp
          subst r
          exact (Nat.find_min hex hk ht).elim
      have hs : Trace (source p n k []) (source p n (k+1) []) [] := by
        simpa only [source,advance,signal,emitted,he,ite_true] using stream_step (p,n,k,[])
      exact (ih (by omega)).trans hs
  have hs : Trace (source p n m []) (source p (n+1) 0 (word q)) [] := by
    rw [Option.mem_def] at hm
    simpa only [source,advance,signal,emitted,word,hm,ite_true,encodek,Option.getD_some] using stream_step (p,n,m,[])
  exact ((reach m le_rfl).trans hs).trans (send_bits _ _ _ _)

def script (a : ℕ → ℚ) (n k : ℕ) := (List.range' n k).flatMap (word ∘ a)

theorem script_succ (a : ℕ → ℚ) (n k : ℕ) :
    script a n (k+1) = word (a n) ++ script a (n+1) k := by
  simp [script,List.range']

theorem send (p : Program) {a : ℕ → ℚ} (hp : computes p a) (n k : ℕ) :
    Trace (source p n 0 []) (source p (n+k) 0 []) (script a n k) := by
  induction k generalizing n with
  | zero => exact Trace.refl _
  | succ k ih =>
    rw [script_succ,show n+(k+1) = n+1+k by omega]
    exact (send_word (hp n)).trans (ih (n+1))

theorem script_length (a : ℕ → ℚ) (n k : ℕ) : k ≤ (script a n k).length := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [script_succ,List.length_append]
    have := ih (n+1)
    have := word_length (a n)
    omega

theorem script_read {a : ℕ → ℚ} (ha : unitSequence a) (n j l : ℕ) (hl : j < l) :
    (parse l (script a n (j+1)))[j]? = some (a (n+j)) := by
  induction j generalizing n l with
  | zero =>
    cases l with
    | zero => omega
    | succ l => rw [script_succ,parse,read_word (ha n)]; rfl
  | succ j ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [script_succ,parse,read_word (ha n),show n + (j+1) = n+1+j by omega]
      exact ih (n+1) l (by omega)

theorem emits_of_trace (p : Program) (e : ℕ)
    (h : ∀ y w, Trace (boot p) y w →
      ∃ s, (run (decode e) (start e) s).output = w)
    {a : ℕ → ℚ} (hp : computes p a) (ha : unitSequence a) : Candidate.emits e a := by
  intro j
  obtain ⟨s,hs⟩ := h _ _ (send p hp 0 (j+1))
  have he : (complete e s)[j]? = some (a j) := by
    unfold complete
    rw [hs]
    simpa only [Nat.zero_add] using script_read ha 0 j _ (script_length a 0 (j+1))
  exact (Filter.eventually_ge_atTop s).mono fun _ ht => complete_keep ht he

end Competing.Tape
