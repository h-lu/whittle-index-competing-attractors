module
public import Solutions.Queue.Fields

/-! The two bounded readers, including key uniqueness. -/
@[expose] public section
set_option autoImplicit false
open Competing.Alg
namespace Competing.Tape

def instEquiv : Instruction ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ⟨fun a => (a.state,a.scanned,a.write,a.direction,a.next,a.emit),
   fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩,
   fun _ => rfl,fun _ => rfl⟩

scoped instance instructionPrim : Primcodable Instruction := Primcodable.ofEquiv _ instEquiv

def cfgEquiv : Config ≃ ℕ × List ℕ × List ℕ × Bits :=
  ⟨fun a => (a.state,a.left,a.right,a.output),
   fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩

scoped instance configPrim : Primcodable Config := Primcodable.ofEquiv _ cfgEquiv

variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]

theorem prBind {o : X → Option A} {f : X → A → Option B} (ho : Primrec o)
    (hf : Primrec (fun p : X × A => f p.1 p.2)) :
    Primrec (fun x => (o x).bind (f x)) := Primrec.option_bind ho (Primrec₂.mk hf)

theorem prGuard {c : X → Bool} {a : X → A} (hc : Primrec c) (ha : Primrec a) :
    Primrec (fun x => do guard (c x); pure (a x) : X → Option A) := by
  refine (Primrec.cond hc (Primrec.option_some.comp ha) (Primrec.const none)).of_eq fun x => ?_
  cases h : c x <;> simp [guard]

theorem pr_and : Primrec₂ and :=
  Primrec₂.mk <| (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq
    fun p => by cases p.1 <;> rfl

theorem pr_readRow : Primrec readRow := by
  unfold readRow
  refine prBind pr_readNat ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  let M := ℕ × Bits
  have p := PR.input (id : (((((Bits × M) × M) × M) × M) × M) × M → _)
  have o := p.snd.fst
  have t := p.fst.snd.fst
  have m := p.fst.fst.snd.fst
  have b := p.fst.fst.fst.snd.fst
  have a := p.fst.fst.fst.fst.snd.fst
  have s := p.fst.fst.fst.fst.fst.snd.fst
  refine prGuard ?_ ?_
  · exact (((((a.nlt (.const 4)).bool.bin (b.nlt (.const 4)).bool pr_and).bin
      (m.nlt (.const 3)).bool pr_and).bin (o.nlt (.const 3)).bool pr_and)).direct
  · exact (((s.pair (a.pair (b.pair (m.pair (t.pair o))))).map
      (Primrec.of_equiv_symm (e := instEquiv))).pair p.snd.snd).direct

theorem pr_readTarget : Primrec readTarget := by
  unfold readTarget
  refine prBind pr_readNat ?_
  refine prBind (pr_readNat.comp (Primrec.snd.comp Primrec.snd)) ?_
  have p := PR.input (id : (Bits × ℕ × Bits) × ℕ × Bits → _)
  have b := p.snd.fst
  have a := p.fst.snd.fst
  exact prGuard ((((PR.const 0).nlt b).bool.bin (a.nle b).bool pr_and).direct)
    (((a.rat.div b.rat).pair p.snd.snd).direct)

theorem prCase {o : X → Option A} {e : X → B} {f : X → A → B} (ho : Primrec o)
    (he : Primrec e) (hf : Primrec (fun p : X × A => f p.1 p.2)) :
    Primrec (fun x => match o x with | none => e x | some a => f x a) := by
  refine (Primrec.option_casesOn ho he (g := f) (Primrec₂.mk hf)).of_eq fun x => ?_
  cases o x <;> rfl

theorem prMany (f : ℕ → Bits → B) (read : Bits → Option (A × Bits))
    (base : Bits → B) (fail : B) (push : A → B → B) (hr : Primrec read)
    (hb : Primrec base) (hp : Primrec₂ push)
    (hz : ∀ w, f 0 w = base w)
    (hs : ∀ n w, f (n+1) w = match read w with
      | none => fail | some p => push p.1 (f n p.2)) : Primrec₂ f := by
  let next : ℕ × Bits → ℕ × Bits := fun p => (p.1-1,match read p.2 with
    | none => [] | some q => q.2)
  have hn : Primrec next :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
      ((prCase (f := fun (_ : ℕ × Bits) (q : A × Bits) => q.2)
        (hr.comp Primrec.snd) (Primrec.const []) (Primrec.snd.comp Primrec.snd)).of_eq
        fun p => by cases read p.2 <;> rfl)
  let update : ℕ × Bits → B → B := fun p b => if p.1 = 0 then base p.2 else
    match read p.2 with | none => fail | some q => push q.1 b
  have hu : Primrec₂ update := by
    refine Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (hb.comp (Primrec.snd.comp Primrec.fst)) ?_
    refine (prCase (f := fun (p : (ℕ × Bits) × B) (q : A × Bits) => push q.1 p.2) (hr.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const fail)
      (hp.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).of_eq ?_
    intro p; cases read p.1.2 <;> rfl
  refine Primrec₂.mk (decrease _ fail Primrec.fst hn hu (fun p h => ?_) ?_)
  · dsimp [next]; omega
  rintro ⟨n,w⟩
  cases n with
  | zero => simp [update,hz]
  | succ n => rw [hs]; cases he : read w <;> simp [update,next,he]

theorem pr_parse : Primrec₂ parse := by
  refine prMany parse readTarget (fun _ => []) [] List.cons pr_readTarget
    (Primrec.const _) Primrec.list_cons (fun _ => rfl) ?_
  intro n w
  rw [parse]
  cases readTarget w <;> rfl

def insertRow (a : Instruction) (m : Option Table) : Option Table := do
  let more ← m
  guard (!more.any fun b => a.state == b.state && a.scanned == b.scanned)
  return a :: more

theorem pr_insertRow : Primrec₂ insertRow := by
  unfold insertRow
  refine Primrec₂.mk <| prBind Primrec.snd ?_
  refine prGuard ?_ (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have p := PR.input (id : ((Instruction × Option Table) × Table) × Instruction → _)
  have a := p.fst.fst.fst.map (Primrec.of_equiv (e := instEquiv))
  have b := p.snd.map (Primrec.of_equiv (e := instEquiv))
  have h := (a.fst.beq b.fst).bin (a.snd.fst.beq b.snd.fst) pr_and
  let key := fun (p : (Instruction × Option Table) × Table) (b : Instruction) =>
    p.1.1.state == b.state && p.1.1.scanned == b.scanned
  have hk : Primrec₂ key := Primrec₂.mk h.direct
  exact Primrec.not.comp (Primrec.list_any Primrec.snd hk)

theorem pr_rows : Primrec₂ rows := by
  refine prMany rows readRow (fun w => if w.isEmpty then some [] else none) none
    insertRow pr_readRow ?_ pr_insertRow (fun _ => rfl) ?_
  · refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
      (Primrec.const (some [])) (Primrec.const none)).of_eq fun w => ?_
    cases w <;> simp
  intro n w
  rw [rows]
  cases readRow w <;> rfl

theorem pr_decode : Primrec decode := by
  unfold decode
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
  have a := pr_readNat.comp (Primrec.list_tail.comp pr_bits)
  have p := PR.input (id : ℕ × ℕ × Bits → _)
  have b := (p.snd.fst.nle p.snd.snd.len).ite
    ((p.snd.fst.bin p.snd.snd pr_rows).bin (.const []) Primrec.option_getD) (.const [])
  refine (prCase (f := fun _ q => if q.1 ≤ q.2.length then
    (rows q.1 q.2).getD [] else []) a (Primrec.const []) b.direct).of_eq ?_
  intro e
  cases readNat (bits e).tail <;> rfl

end Competing.Tape
