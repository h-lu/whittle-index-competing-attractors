module
public import Solutions.Compiler.Table

/-! Assign addresses to blocks, allowing a return address inside the block. -/
@[expose] public section
set_option autoImplicit false
namespace Competing.Tape.Block
open Alg Code

def space : Code → ℕ
  | .idle | .out | .back | .put _ | .emit _ => 1
  | .seq p q => space p + space q
  | .branch _ p q => 1 + (space p + space q)
  | .loop _ p => 1 + space p

def jump (s : ℕ) (f : Symbol → Bool) (a b : ℕ) :=
  page s id 1 (fun z => if f z then a else b) 0

def make : Code → ℕ → ℕ → Table
  | .idle,s,e => page s id 1 (fun _ => e) 0
  | .out,s,e => page s id 0 (fun _ => e) 0
  | .back,s,e => page s id 2 (fun _ => e) 0
  | .put a,s,e => page s (fun _ => a) 1 (fun _ => e) 0
  | .emit b,s,e => page s id 1 (fun _ => e) (if b then 2 else 1)
  | .seq p q,s,e => make p s (s+space p) ++ make q (s+space p) e
  | .branch f p q,s,e =>
    jump s f (s+1) (s+1+space p) ++ (make p (s+1) e ++ make q (s+1+space p) e)
  | .loop f p,s,e => jump s f (s+1) e ++ make p (s+1) s

theorem space_pos (p : Code) : 0 < space p := by
  induction p <;> simp only [space] <;> omega

theorem make_span (p : Code) (s e : ℕ) : Span s (space p) (make p s e) := by
  induction p generalizing s e with
  | seq p q hp hq => exact (hp _ _).append (hq _ _)
  | branch f p q hp hq =>
    rw [make,space]
    exact (page_span _ _ _ _ _).append ((hp _ _).append (hq _ _))
  | loop f p hp =>
    rw [make,space]
    exact (page_span _ _ _ _ _).append (hp _ _)
  | _ => exact page_span _ _ _ _ _

theorem pr_serialize : Primrec serialize := by
  have r := direct (Primrec.of_equiv (e := instEquiv))
  have f := pr_frame
  exact ((((((r.fst.map f).append (r.snd.fst.map f)).append (r.snd.snd.fst.map f)).append
    (r.snd.snd.snd.fst.map f)).append (r.snd.snd.snd.snd.fst.map f)).append
    (r.snd.snd.snd.snd.snd.map f)).direct

theorem pr_index : Primrec index := by
  have t := PR.input (id : Table → _)
  have w := ((t.listMap pr_serialize).map Primrec.list_flatten).congr
    (h := fun t => List.flatMap serialize t) (fun _ => by simp [List.flatMap_def])
  exact (((PR.const true).cons ((t.len.map pr_frame).append w)).map pr_numeral).direct

variable {X : Type} [Primcodable X] {s e : X → ℕ}

theorem pr_page (w d o) (hs : PR id s) {z : X → Symbol → ℕ}
    (hz : ∀ a, PR id (fun x => z x a)) :
    PR id (fun x => page (s x) w d (z x) o) := by
  have h (a : Symbol) : PR id (fun x => row (s x) w d (z x) o a) :=
    (hs.pair ((PR.const a.val).pair ((PR.const (w a).val).pair ((PR.const d.val).pair
      ((hz a).pair (.const o.val)))))).map (Primrec.of_equiv_symm (e := instEquiv))
  exact (h 0).cons ((h 1).cons ((h 2).cons ((h 3).cons (.const []))))

theorem pr_jump {u v : X → ℕ} (f : Symbol → Bool) (hs : PR id s)
    (hu : PR id u) (hv : PR id v) :
    PR id (fun x => jump (s x) f (u x) (v x)) := by
  apply pr_page id 1 0 hs (z := fun x a => if f a then u x else v x)
  intro a
  cases he : f a <;> simp <;> assumption

theorem pr_make (p : Code) (hs : PR id s) (he : PR id e) :
    PR id (fun x => make p (s x) (e x)) := by
  induction p generalizing s e with
  | seq p q hp hq =>
    have hn := hs.nadd (.const (space p))
    exact (hp hs hn).append (hq hn he)
  | branch f p q hp hq =>
    have hn := hs.nadd (.const 1)
    have hj := hn.nadd (.const (space p))
    exact (pr_jump f hs hn hj).append ((hp hn he).append (hq hj he))
  | loop f p hp =>
    have hn := hs.nadd (.const 1)
    exact (pr_jump f hs hn he).append (hp hn hs)
  | _ =>
    simp only [make]
    exact pr_page _ _ _ hs (z := fun x _ => e x) (fun _ => he)

end Competing.Tape.Block
