module
public import Solutions.Machine.Legal

/-! One step of the universal interpreter, with a reverse output
stack. A zero lookup flag leaves all four fields unchanged. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Competing.Tape Competing.Alg


def act (u : Tape.Config × Order) : Tape.Config :=
  let x := u.1
  let c := u.2
  let w := c.2.1
  let d := c.2.2.1
  let o := c.2.2.2.2
  let l := x.left
  let t := x.right.tail
  let mv := if d == 0 then (l.tail,scanned l::w::t) else
    if d == 1 then (l,w::t) else (w::l,t)
  let out := if o == 0 then x.output else x.output ++ [o == 2]
  if c.1 == 0 then x else ⟨c.2.2.2.1,mv.1,mv.2,out⟩

theorem act_simple : Simple act := by
  have hx : Simple (fun u : Tape.Config × Order => data u.1) :=
    Simple.fields.comp Simple.fst
  have hc : Simple (fun u : Tape.Config × Order => u.2) := Simple.snd
  have hw := hc.right.left
  have hd := hc.right.right.left
  have ho := hc.right.right.right.right
  have hl := hx.right.left
  have ht := hx.right.right.left.popSymbol
  have hm := (hd.same 0).branch (hl.popSymbol.pair (hl.scan.pushSymbol (hw.pushSymbol ht)))
    ((hd.same 1).branch (hl.pair (hw.pushSymbol ht)) ((hw.pushSymbol hl).pair ht))
  have hu := hx.right.right.right
  have he := (ho.same 0).branch hu ((ho.same 2).push hu)
  have hv := (hc.left.same 0).branch hx
    (hc.right.right.right.left.pair (hm.left.pair (hm.right.pair he)))
  apply Simple.cfg.mpr
  convert hv using 1
  funext u
  unfold act
  dsimp only
  by_cases h : u.2.1 = 0
  · simp [h]
  by_cases ho' : u.2.2.2.2.2 = 0 <;> simp [data,h,ho']

def request (e : ℕ) (x : Tape.Config) : Key := (e,x.state,scanned x.right)
theorem request_simple :
    Simple (fun z : ℕ × Tape.Config => request z.1 z.2) :=
  Simple.fst.pair ((Simple.fields.comp Simple.snd).left.pair
    (Simple.fields.comp Simple.snd).right.right.left.scan)

theorem act_step {e k : ℕ} {x : Tape.Config} (h : Good e k x) :
    act (x,command (request e x)) = step (decode e) x := by
  unfold request
  rw [scan_read h.right.head,command,query,step]
  dsimp only
  cases hr : (decode e).find? (fun r => r.state == x.state && r.scanned == x.right.headD 0)
  · rfl
  next r =>
    unfold act
    dsimp only
    rw [scan_read h.left.head]
    simp only [beq_iff_eq]
    cases r.direction with
    | zero => rfl
    | succ n =>
      cases n <;> rfl

end Competing.Calendar.Machine
