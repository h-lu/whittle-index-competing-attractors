module
public import Solutions.Machine.Lookup

/-! A single circuit loads the input tape from the actual
description number, with an explicit end marker. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Competing.Tape Competing.Alg


theorem Total.one {f : ℕ → ℕ} (h : Primrec f) : Total f :=
  (Total.triple (h.comp (Primrec.fst (β := ℕ × ℕ)))).comp
    (Simple.id.pair ((Simple.nat 0).pair (Simple.nat 0))).total

theorem Total.two {f : ℕ × ℕ → ℕ} (h : Primrec f) : Total f :=
  (Total.triple (h.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).comp
    (Simple.fst.pair (Simple.snd.pair (Simple.nat 0))).total

theorem Total.load {w : ℕ → List ℕ} (h : Primrec w) : Total w := by
  let v := fun e => (w e).reverse
  have hv : Primrec v := Primrec.list_reverse.comp h
  let digit := fun a : ℕ × ℕ => if a.2 < (v a.1).length then (v a.1).getD a.2 0 + 1 else 0
  have hd : Primrec digit :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp (hv.comp Primrec.fst)))
      (Primrec.succ.comp ((Primrec.list_getD 0).comp (hv.comp Primrec.fst) Primrec.snd))
      (Primrec.const 0)
  let r := fun e k => ((v e).take k).reverse
  let b := fun u : ℕ × ℕ × List ℕ =>
    let d := digit (u.1,u.2.1)
    if decide (0 < d) then (d-1) :: u.2.2 else u.2.2
  have hb : Total b := by
    have ht : Total (fun u : ℕ × ℕ × List ℕ => digit (u.1,u.2.1)) :=
      (two hd).comp (Simple.fst.pair Simple.snd.left).total
    exact (Simple.fst.pos.branch (Simple.fst.dec.pushSymbol Simple.snd) Simple.snd).total.comp
      (ht.pair Simple.snd.right.total)
  have hn := one (Primrec.list_length.comp hv)
  refine (repeatSteps r hn (by simpa [r] using (Simple.blank (X := ℕ)).total) hb ?_).congr ?_
  · intro e i
    by_cases hi : i < (v e).length
    · dsimp only [r,b,digit]
      rw [List.take_succ_eq_append_getElem hi,ite_eq_left hi,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
      simp
    simp [r,b,digit,hi,List.take_of_length_le (le_of_not_gt hi),
      List.take_of_length_le (by omega : (v e).length ≤ i+1)]
  intro e
  rw [show r e (v e).length = (v e).reverse by simp [r]];simp [v]

theorem start_total : Total start := by
  have h : Total (fun e => (start e).right) :=
    Total.load (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ((Primrec.of_equiv (e := cfgEquiv)).comp pr_start))))
  let f := fun w : List ℕ => (⟨0,[],w,[]⟩ : Tape.Config)
  have hf : Simple f := Simple.cfg.mpr <| (Simple.nat _).pair
    (Simple.blank.pair (Simple.id.pair Simple.nil))
  exact hf.total.comp h

def loader : Device ℕ Tape.Config := start_total.choose
theorem load_time (e) : ∃ n, loader.Result e n (start e) := start_total.choose_spec e

end Competing.Calendar.Machine
