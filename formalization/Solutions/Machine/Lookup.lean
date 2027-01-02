module
public import Solutions.Machine.Tracks

/-! Instruction lookup for the exact frozen encoding, including
invalid tables and absent keys. Only five digital fields are
transmitted to the tape control. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Competing.Tape Competing.Alg

abbrev Key := ℕ × ℕ × ℕ
abbrev Order := ℕ × ℕ × ℕ × ℕ × ℕ

def query (z : Key) : Option Instruction :=
  (decode z.1).find? fun r => r.state == z.2.1 && r.scanned == z.2.2

def command (z : Key) : Order :=
  match query z with
  | none => (0,0,0,0,0)
  | some r => (1,r.write,r.direction,r.next,r.emit)

theorem query_prim : Primrec query := by
  let p := PR.input (id : Key × Instruction → _)
  let r := p.snd.map (Primrec.of_equiv (e := instEquiv))
  have hk : Primrec₂ (fun z : Key => fun r : Instruction =>
      r.state == z.2.1 && r.scanned == z.2.2) :=
    Primrec₂.mk ((r.fst.beq p.fst.snd.fst).bin (r.snd.fst.beq p.fst.snd.snd) pr_and).direct
  have hd : Primrec (fun z : Key => decode z.1) := pr_decode.comp Primrec.fst
  have hl := Primrec.list_findIdx hd hk
  exact (Primrec.list_getElem?.comp hd hl).of_eq fun _ =>
    List.find?_eq_getElem?_findIdx.symm

theorem command_prim : Primrec command := by
  let p := PR.input (id : Key × Instruction → _)
  let r := (p.snd.map (Primrec.of_equiv (e := instEquiv))).snd.snd
  refine (prCase (f := fun (_ : Key) (v : Instruction) =>
    (1,v.write,v.direction,v.next,v.emit)) query_prim (Primrec.const (0,0,0,0,0))
    ((PR.const 1).pair r).direct).of_eq ?_
  intro x;unfold command;cases query x <;> rfl

theorem command_total : Total command := by
  let p := PR.input (id : Key → _)
  let r := p.map command_prim
  exact (Total.triple r.fst.direct).pair ((Total.triple r.snd.fst.direct).pair
    ((Total.triple r.snd.snd.fst.direct).pair ((Total.triple r.snd.snd.snd.fst.direct).pair
      (Total.triple r.snd.snd.snd.snd.direct))))

def reader : Device Key Order := command_total.choose

theorem reader_total (z) : ∃ n, reader.Result z n (command z) := command_total.choose_spec z

def states (e : ℕ) := insert 0 ((decode e).map Instruction.next).toFinset
def keys (e : ℕ) := (states e) ×ˢ Finset.range 4

theorem finite_time (e) : ∃ t : ℕ, ∀ s ∈ states e, ∀ a < 4, ∀ k ≥ t,
    reader.Result (e,s,a) k (command (e,s,a)) := by
  choose m hm using reader_total
  refine ⟨(keys e).sup (fun z => m (e,z)),fun s hs a ha k hk => ?_⟩
  exact (hm _).later ((Finset.le_sup (f := fun z => m (e,z))
    (show (s,a) ∈ keys e from Finset.mem_product.mpr ⟨hs,Finset.mem_range.mpr ha⟩)).trans hk)

end Competing.Calendar.Machine
