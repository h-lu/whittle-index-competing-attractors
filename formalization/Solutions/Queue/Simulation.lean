module
public import Solutions.Queue.Reader

/-! Finite-time simulation on an arbitrary description, valid or invalid. -/
@[expose] public section
set_option autoImplicit false
open Competing.Alg
namespace Competing.Tape

theorem pr_start : Primrec start := by
  have h := (direct pr_bits).listMap (Primrec.nat_add.comp (Primrec.const 1) toDigit)
  exact (((PR.const (0:ℕ)).pair ((PR.const ([] : List ℕ)).pair
    ((h.append (.const [3])).pair (.const ([] : Bits))))).map
      (Primrec.of_equiv_symm (e := cfgEquiv))).direct

def move (x : Config) (r : Instruction) : Config :=
  let (l, w) := match r.direction with
    | 0 => (x.left.tail, x.left.headD 0 :: r.write :: x.right.tail)
    | 1 => (x.left, r.write :: x.right.tail)
    | _ => (r.write :: x.left, x.right.tail)
  let out := if r.emit = 0 then x.output else x.output ++ [r.emit == 2]
  ⟨r.next, l, w, out⟩

theorem pr_head : Primrec (fun l : List ℕ => l.headD 0) :=
  (Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)).of_eq fun _ =>
    List.headD_eq_head?_getD.symm

theorem pr_move : Primrec₂ move := by
  have p := PR.input (id : Config × Instruction → _)
  have r := p.snd.map (Primrec.of_equiv (e := instEquiv))
  have x := p.fst.map (Primrec.of_equiv (e := cfgEquiv))
  have d := r.snd.snd.snd.fst
  have b := r.snd.snd.fst
  have o := r.snd.snd.snd.snd.snd
  have l := x.snd.fst
  have w := x.snd.snd.fst.map Primrec.list_tail
  have lt := (l.map Primrec.list_tail).pair ((l.map pr_head).cons (b.cons w))
  have st := l.pair (b.cons w)
  have rt := (b.cons l).pair w
  have mv := (d.eq (.const 0)).ite lt ((d.eq (.const 1)).ite st rt)
  have out := x.snd.snd.snd
  have e := (o.eq (.const 0)).ite out (out.append ((o.beq (.const 2)).cons (.const [])))
  have z := (r.snd.snd.snd.snd.fst.pair (mv.fst.pair (mv.snd.pair e))).map
    (Primrec.of_equiv_symm (e := cfgEquiv))
  refine Primrec₂.mk (z.direct.of_eq ?_)
  rintro ⟨x,⟨s,a,b,_|_|d,t,o⟩⟩ <;> rfl

def hitKey (x : Config) (r : Instruction) :=
  r.state == x.state && r.scanned == x.right.headD 0

theorem pr_step : Primrec₂ step := by
  have p := PR.input (id : (Table × Config) × Instruction → _)
  have r := p.snd.map (Primrec.of_equiv (e := instEquiv))
  have x := p.fst.snd.map (Primrec.of_equiv (e := cfgEquiv))
  have hk : Primrec₂ (fun a : Table × Config => hitKey a.2) :=
    Primrec₂.mk ((r.fst.beq x.fst).bin
      (r.snd.fst.beq (x.snd.snd.fst.map pr_head)) pr_and).direct
  have hl := Primrec.list_findIdx Primrec.fst hk
  have hf : Primrec (fun a : Table × Config => a.1.find? (hitKey a.2)) :=
    (Primrec.list_getElem?.comp Primrec.fst hl).of_eq fun _ =>
      List.find?_eq_getElem?_findIdx.symm
  refine Primrec₂.mk ((prCase (f := fun a : Table × Config => move a.2)
      hf Primrec.snd (pr_move.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq ?_)
  rintro ⟨T,x⟩
  simp only [step]
  split <;> rename_i hcase <;> erw [hcase]
  rfl

theorem pr_run : Primrec₂ (fun e s => run (decode e) (start e) s) :=
  recSteps _ start (fun e p => step (decode e) p.2) pr_start
    (Primrec₂.mk (pr_step.comp (pr_decode.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (fun _ => rfl) (fun _ _ => rfl)

theorem pr_complete : Primrec₂ complete := by
  have w := (direct (pr_run.comp Primrec.fst Primrec.snd)).map
    (Primrec.of_equiv (e := cfgEquiv))
  exact Primrec₂.mk (w.snd.snd.snd.len.bin w.snd.snd.snd pr_parse).direct

theorem pr_next : Primrec₂ (fun e p => serve (p.1+1) (complete e (p.1+1)) p.2 :
    ℕ → ℕ × (ℚ × ℕ) → ℚ × ℕ) := by
  have x := PR.input (id : ℕ × ℕ × ℚ × ℕ → _)
  have s := x.snd.fst.nadd (.const 1)
  have l := x.fst.bin s pr_complete
  have o := l.bin x.snd.snd.snd Primrec.list_getElem?
  have p := PR.input (id : (ℕ × ℕ × ℚ × ℕ) × ℚ → _)
  have v := p.snd
  have u := p.fst.snd.snd.fst
  have j := p.fst.snd.snd.snd
  have inc := (PR.const (1:ℚ)).div (p.fst.snd.fst.nadd (.const 1)).rat
  have hi := (v.le (u.add inc)).ite v (u.add inc)
  have lo := u.minus inc
  have h := (lo.le hi).ite hi lo
  let g := fun (a : ℕ × ℕ × ℚ × ℕ) (b : ℚ) =>
    let s := ((a.2.1+1:ℕ) : ℚ)
    let r := max (a.2.2.1 - 1/s) (min b (a.2.2.1 + 1/s))
    (r, if r = b then a.2.2.2+1 else a.2.2.2)
  have hg : Primrec (fun p : (ℕ × ℕ × ℚ × ℕ) × ℚ => g p.1 p.2) := by
    refine (h.pair ((h.eq v).ite (j.nadd (.const 1)) j)).direct.of_eq ?_
    intro a
    simp only [g,max_def,min_def,id]
  refine Primrec₂.mk ((prCase (f := g) o.direct x.snd.snd.direct hg).of_eq ?_)
  intro a
  simp only [serve,id]
  split <;> rename_i hcase <;> erw [hcase]

theorem pr_queue : Primrec₂ queue :=
  recSteps _ (fun _ => (0,0)) _ (Primrec.const _) pr_next (fun _ => rfl) (fun _ _ => rfl)

theorem computable_h : Computable (fun es : ℕ × ℕ => nameQ (h es.1 es.2)) := by
  have p := PR.input (id : ℕ × ℕ → _)
  exact ((p.fst.eq (.const 0)).ite (.const (0:ℚ))
    (p.fst.bin p.snd pr_queue).fst).qname.direct.to_comp

end Competing.Tape
