module
public import Solutions.Compiler.Counter

/-! Synthesis of counter code by induction on Mathlib's vector
presentation of primitive recursion. Registers below the destination
are restored. Scratch registers need no initial values. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Counter
open Cmd List.Vector

abbrev Vec := List.Vector ℕ
variable {n m d : ℕ} {P : Fin n → ℕ} {x y : Store} {a : Vec n}

def Holds (x : Store) (P : Fin n → ℕ) (a : Vec n) := ∀ i, x (P i) = a.get i
def Below (P : Fin n → ℕ) (d : ℕ) := ∀ i, P i < d

theorem Below.mono (hp : Below P d) (h : d ≤ m) : Below P m :=
  fun i => (hp i).trans_le h
theorem Holds.keep (ha : Holds x P a) (hp : Below P d) (h : Same d x y) : Holds y P a :=
  fun i => (h _ (hp i)).trans (ha i)
theorem Holds.head {P : Fin (n+1) → ℕ} {a : Vec (n+1)} (ha : Holds x P a) :
    x (P 0) = a.head := (ha 0).trans (get_zero a)
theorem Holds.tail {P : Fin (n+1) → ℕ} {a : Vec (n+1)} (ha : Holds x P a) :
    Holds x (fun i : Fin n => P i.succ) a.tail :=
  fun i => (ha _).trans (get_tail_succ a i).symm

def Can (f : Vec n → ℕ) : Prop :=
  ∀ d P, Below P d → ∃ p, ∀ x a, Holds x P a →
    ∃ y, Run p x y [] ∧ Same d x y ∧ y d = f a

def alignment (d : ℕ) (i : Fin n) := d + i.val

theorem prepare (g : Fin m → Vec n → ℕ) (hg : ∀ i, Can (g i))
    (hp : Below P d) :
    ∃ p, ∀ x a, Holds x P a → ∃ y, Run p x y [] ∧ Same d x y ∧
      ∀ i, y (alignment d i) = g i a := by
  induction m generalizing d with
  | zero =>
    exact ⟨idle,fun x _ _ => ⟨x,.idle _,fun _ _ => rfl,fun i => i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨p,hp'⟩ := hg 0 d P hp
    obtain ⟨q,hq⟩ := ih (fun i => g i.succ) (fun i => hg i.succ) (hp.mono (Nat.le_succ d))
    refine ⟨p ;; q, fun x a ha => ?_⟩
    obtain ⟨y,hy,hs,he⟩ := hp' x a ha
    obtain ⟨z,hz,ht,hg⟩ := hq y a (ha.keep hp hs)
    refine ⟨z,.seq hy hz,hs.trans (ht.cut (by omega)),fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact (ht d (by omega)).trans he
    | succ i =>
      rw [show alignment d i.succ = alignment (d+1) i by simp [alignment];omega]
      exact hg _

theorem Can.compose {f : Vec m → ℕ} (hf : Can f) (g : Fin m → Vec n → ℕ)
    (hg : ∀ i, Can (g i)) : Can (fun a => f (ofFn fun i => g i a)) := by
  intro d P hp
  obtain ⟨p,hp'⟩ := prepare g hg (hp.mono (Nat.le_succ d))
  have he : Below (alignment (n := m) (d+1)) (d+m+1) := by intro i; unfold alignment; omega
  obtain ⟨q,hq⟩ := hf _ _ he
  refine ⟨p ;; q ;; copy (d+m+1) d (d+m+2),fun x a ha => ?_⟩
  obtain ⟨y,hy,hs,hi⟩ := hp' x a ha
  obtain ⟨z,hz,ht,hz'⟩ := hq y (ofFn fun i => g i a) (fun i => by rw [hi,get_ofFn])
  obtain ⟨w,hw,hu,hw'⟩ := copy_run z (by omega : d+m+1 ≠ d)
    (by omega : d+m+1 < d+m+2) (by omega)
  exact ⟨w,.seq hy (.seq hz hw),(hs.cut (by omega)).trans ((ht.cut (by omega)).trans hu),
    hw'.trans hz'⟩

def env (P : Fin n → ℕ) (d : ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (d+1) (Fin.cases (d+2) P)

theorem env_below (hp : Below P d) : Below (env P d) (d+3) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Nat.lt_succ_of_le (Nat.le_succ _)
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Nat.lt_succ_self _
    | succ i => exact (hp i).trans_le (by omega)

theorem Holds.extend (ha : Holds x P a) {k l : ℕ}
    (hk : x (d+1) = k) (hl : x (d+2) = l) :
    Holds x (env P d) (k ::ᵥ l ::ᵥ a) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [env,Fin.cases_zero,get_cons_zero]
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa only [env,Fin.cases_zero,Fin.cases_succ,get_cons_succ,get_cons_zero]
    | succ i => simpa only [env,Fin.cases_succ,get_cons_succ] using ha i

def body (d : ℕ) (q : Cmd) : Cmd :=
  q ;; copy (d+3) (d+2) (d+4) ;; add (d+1)

theorem repeat_run {g : Vec (n+2) → ℕ} {q : Cmd} (hp : Below P d)
    (hq : ∀ x a, Holds x (env P d) a →
      ∃ y, Run q x y [] ∧ Same (d+3) x y ∧ y (d+3) = g a)
    (r : ℕ → ℕ) (hr : ∀ k, r (k+1) = g (k ::ᵥ r k ::ᵥ a)) (ha : Holds x P a)
    (l k : ℕ) (h0 : x d = l) (h1 : x (d+1) = k) (h2 : x (d+2) = r k) :
    ∃ y, Run (count d (body d q)) x y [] ∧ Same d x y ∧ y (d+2) = r (k+l) := by
  induction l generalizing x k with
  | zero => exact ⟨x,.stop h0,fun _ _ => rfl,h2⟩
  | succ l ih =>
    let z := down x d
    have sz : Same d x z := .set _ _ _
    have z0 : z d = l := by simp [z,down,h0]
    have z1 : z (d+1) = k := (get_diff _ (by omega : d+1 ≠ d) _).trans h1
    have z2 : z (d+2) = r k := (get_diff _ (by omega : d+2 ≠ d) _).trans h2
    obtain ⟨t,ht,st,te⟩ := hq z _ ((ha.keep hp sz).extend z1 z2)
    obtain ⟨v,hv,sv,ve⟩ := copy_run t (by omega : d+3 ≠ d+2)
      (by omega : d+3 < d+4) (by omega)
    let u := up v (d+1)
    have su : Same (d+1) v u := .set _ _ _
    have szv := (st.cut (by omega : d+2 ≤ d+3)).trans sv
    have szu := (szv.cut (by omega : d+1 ≤ d+2)).trans su
    have sxu := sz.trans (szu.cut (by omega))
    have u0 := (szu d (by omega)).trans z0
    have u1 : u (d+1) = k+1 := by rw [show u (d+1) = v (d+1)+1 from get_set _ _ _,
      szv _ (by omega),z1]
    have u2 : u (d+2) = r (k+1) := by
      rw [show u (d+2) = v (d+2) from get_diff _ (by omega) _,ve,te,hr]
    obtain ⟨y,hy,sy,ye⟩ := ih (ha.keep hp sxu) (k+1) u0 u1 u2
    rw [show k + l.succ = k+1+l by omega]
    exact ⟨y,.loop (by omega) (.seq ht (.seq hv (.add _ _))) hy,sxu.trans sy,ye⟩

theorem Can.prec {f : Vec n → ℕ} {g : Vec (n+2) → ℕ} (hf : Can f) (hg : Can g) :
    Can (fun v : Vec (n+1) =>
      v.head.rec (f v.tail) fun k t => g (k ::ᵥ t ::ᵥ v.tail)) := by
  intro d P hp
  let Q := fun i : Fin n => P i.succ
  have hQ : Below Q d := fun i => hp _
  obtain ⟨p,hp'⟩ := hf _ _ (hQ.mono (by omega : d ≤ d+2))
  obtain ⟨q,hq⟩ := hg _ _ (env_below hQ)
  refine ⟨copy (P 0) d (d+1) ;; erase (d+1) ;; p ;; count d (body d q) ;;
    copy (d+2) d (d+3),fun x a ha => ?_⟩
  obtain ⟨y,hy,sy,ye⟩ := copy_run x (hp 0).ne (by have := hp 0;omega : P 0 < d+1) (by omega)
  let z := set y (d+1) 0
  have sz : Same (d+1) y z := .set _ _ _
  have sxz := sy.trans (sz.cut (by omega))
  obtain ⟨t,ht,st,te⟩ := hp' z _ (ha.tail.keep hQ sxz)
  let r : ℕ → ℕ := fun l : ℕ => l.rec (f a.tail) fun k s => g (k ::ᵥ s ::ᵥ a.tail)
  have t0 : t d = a.head := (st d (by omega)).trans
    ((sz d (by omega)).trans (ye.trans ha.head))
  have t1 : t (d+1) = 0 := (st _ (by omega)).trans (get_set _ _ _)
  have sxt := sxz.trans (st.cut (by omega))
  obtain ⟨v,hv,sv,ve⟩ := repeat_run hQ hq r (fun _ => rfl)
    (ha.tail.keep hQ sxt) _ 0 t0 t1 te
  obtain ⟨w,hw,sw,we⟩ := copy_run v (by omega : d+2 ≠ d)
    (by omega : d+2 < d+3) (by omega)
  rw [zero_add] at ve
  exact ⟨w,.seq hy (.seq (erase_run _ _) (.seq ht (.seq hv hw))),
    sxt.trans (sv.trans sw),we.trans ve⟩

theorem generate {f : Vec n → ℕ} (h : Nat.Primrec' f) : Can f := by
  induction h with
  | zero =>
    exact fun d _ _ => ⟨erase d,fun x _ _ =>
      ⟨_,erase_run _ x,Same.set _ _ _,get_set _ _ _⟩⟩
  | succ =>
    intro d P hp
    refine ⟨copy (P 0) d (d+1) ;; add d,fun x a ha => ?_⟩
    obtain ⟨y,hy,sy,ye⟩ := copy_run x (hp 0).ne (Nat.lt_succ_of_lt (hp 0))
      (Nat.lt_succ_self _)
    refine ⟨_,.seq hy (.add _ _),sy.trans (.set _ _ _),?_⟩
    simp [up,ye,ha.head]
  | get i =>
    intro d P hp
    refine ⟨copy (P i) d (d+1),fun x a ha => ?_⟩
    obtain ⟨y,hy,sy,ye⟩ := copy_run x (hp i).ne (Nat.lt_succ_of_lt (hp i))
      (Nat.lt_succ_self _)
    exact ⟨y,hy,sy,ye.trans (ha i)⟩
  | comp g _ _ hf hg => exact hf.compose g hg
  | prec _ _ hf hg => exact hf.prec hg

theorem unary {f : ℕ → ℕ} (hf : Primrec f) (hd : 0 < d) :
    ∃ p, ∀ x, ∃ y, Run p x y [] ∧ Same d x y ∧ y d = f (x 0) := by
  obtain ⟨p,hp⟩ := generate (Nat.Primrec'.prim_iff₁.mpr hf) d (fun _ => 0) (fun _ => hd)
  refine ⟨p,fun x => ?_⟩
  obtain ⟨y,hy,hs,he⟩ := hp x (ofFn (fun _ => x 0)) (fun i => by rw [get_ofFn])
  exact ⟨y,hy,hs,he.trans (congrArg f ((get_zero _).symm.trans (get_ofFn _ _)))⟩

def emitReg (i : ℕ) := test i idle (sub i ;; test i (print false) (print true))

theorem emit_run (x : Store) (i : ℕ) (h : x i ≤ 2) :
    ∃ y, Run (emitReg i) x y (emitted (x i)) ∧ Same i x y := by
  rcases (by omega : x i = 0 ∨ x i = 1 ∨ x i = 2) with he|he|he <;> rw [he]
  · exact ⟨x,.zero he (.idle _),fun _ _ => rfl⟩
  · exact ⟨_,.pos (by omega) (.seq (.sub _ _ (by omega))
      (.zero (by simp [down,he]) (.print _ _))),.set _ _ _⟩
  · exact ⟨_,.pos (by omega) (.seq (.sub _ _ (by omega))
      (.pos (by simp [down,he]) (.print _ _))),.set _ _ _⟩

theorem counter_stream :
    ∃ p, ∀ x, ∃ y, Run p x y (emitted (output (x 0))) ∧ y 0 = update (x 0) := by
  obtain ⟨p,hp⟩ := unary pr_update (by decide : 0 < 1)
  obtain ⟨q,hq⟩ := unary pr_output (by decide : 0 < 2)
  refine ⟨p ;; q ;; emitReg 2 ;; copy 1 0 2,fun x => ?_⟩
  obtain ⟨y,hy,sy,ye⟩ := hp x
  obtain ⟨z,hz,sz,ze⟩ := hq y
  rw [sy _ (by decide)] at ze
  have hb : z 2 ≤ 2 := by
    rw [ze]
    unfold output signal
    split
    · decide
    · exact Nat.add_le_add_left (Bool.toNat_le _) 1
  obtain ⟨u,hu,su⟩ := emit_run z _ hb
  obtain ⟨v,hv,_,ve⟩ := copy_run u (by decide : 1 ≠ 0) (by decide : 1 < 2) (by decide)
  have H := Run.seq hy (.seq hz (.seq hu hv))
  simp only [List.nil_append,List.append_nil,ze] at H
  exact ⟨v,H,ve.trans ((su _ (by decide)).trans ((sz _ (by decide)).trans ye))⟩

end Competing.Tape.Counter
