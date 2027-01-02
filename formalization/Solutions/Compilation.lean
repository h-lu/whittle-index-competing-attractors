module
public import Solutions.Compiler.Bundle
public import Solutions.Compiler.Primitive

/-! One backedge implements repeated simulation. The uniform translator
uses a fixed finite counter program and a variable finite initialization. -/
@[expose] public section
set_option autoImplicit false
namespace Competing
open Tape Tape.Block

namespace Tape.Block
variable {m : ℕ} {p : Counter.Cmd}
def machine (p : Counter.Cmd) :=
  ∀ x, ∃ y, Counter.Run p x y (emitted (output (x 0))) ∧ y 0 = update (x 0)

theorem execute_trace (hp : machine p) (hm : capacity p ≤ m)
    {t : Table} (hk : t.Pairwise separate) (ht : make (lower m p) 1 1 ⊆ t)
    {i j : ℕ} {w : Bits} (hr : Trace i j w)
    {a : Config} {x : Counter.Store} {u : Bits}
    (ha : Fits a 1 (mem m x) 0 u) (he : x 0 = i) :
    ∃ b y, Reach t a b ∧ Fits b 1 (mem m y) 0 (u ++ w) ∧ y 0 = j := by
  induction hr generalizing a x u with
  | refl i => exact ⟨a,x,Reach.refl _ _,by rw [List.append_nil];exact ha,he⟩
  | step i =>
    obtain ⟨y,hy,ye⟩ := hp x
    rw [he] at hy ye
    obtain ⟨b,hb,fb⟩ := (lower_ok _ hm hy).execute hk ht ha
    exact ⟨b,y,hb,fb,ye⟩
  | trans _ _ h1 h2 =>
    obtain ⟨b,y,hb,fb,yb⟩ := h1 ha he
    obtain ⟨c,z,hc,fc,zc⟩ := h2 fb yb
    exact ⟨c,z,hb.trans hc,by rw [← List.append_assoc];exact fc,zc⟩

theorem translate_trace (hp : machine p) (hm : capacity p ≤ m) (hpos : 0 < m)
    (P : Program) (r j : ℕ) (w : Bits) (hr : Trace (boot P) j w) :
    let e := build (lower m p) (add m 0) (boot P) r
    ∃ s, (run (decode e) (start e) s).output = w := by
  let c := lower m p
  let e := build c (add m 0) (boot P) r
  let t := bundle c (add m 0) (boot P) r
  have hk := (bundle_span c (add m 0) (boot P) r).keys
  have ht : t ⊆ t := List.Subset.refl _
  obtain ⟨a,x,ha,fa,xe⟩ := booted c m (boot P) r e hpos
  obtain ⟨b,y,hb,fb,_⟩ := execute_trace hp hm hk (subL (subR ht)) hr fa xe
  obtain ⟨s,hs⟩ := ha.trans hb
  exact ⟨s,by rw [decode_build,hs];exact fb.output⟩

end Tape.Block

theorem Solution.proves_compilation : Candidate.compilation := by
  obtain ⟨p,hp⟩ := Tape.Counter.counter_stream
  let m := capacity p + 1
  let c := lower m p
  refine ⟨_,(pr_translator c (add m 0)).to_comp,fun P r =>
    ⟨build_gt _ _ _ _,fun a ha hu => ?_⟩⟩
  exact emits_of_trace P _ (translate_trace hp (Nat.le_succ _) (Nat.succ_pos _) P r) ha hu

end Competing
