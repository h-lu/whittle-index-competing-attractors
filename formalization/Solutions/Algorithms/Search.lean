module
public import Solutions.Algorithms.Uniform

/-! Certified exhaustive search. The input supplied to the machine is
the Encodable name of u x. Every printed value comes from an accepted
certificate and every available certificate suffices for termination. -/
@[expose] public section
set_option autoImplicit false
open Encodable
open scoped Classical
namespace Competing
variable {X U B W : Type} [Primcodable U] [Primcodable B] [Primcodable W]

theorem Prints.unique {c : Program} {u : U} {x y : B} (hx : Prints c u x)
    (hy : Prints c u y) : x = y := encode_injective (Part.mem_unique hx hy)

theorem Prints.halts {c : Program} {u : U} {x : B} (h : Prints c u x) : Halts c u :=
  Part.dom_iff_mem.mpr ⟨_,h⟩

namespace Alg

theorem program_of_part {f : U →. B} (h : Partrec f) :
    ∃ c : Program, ∀ a : U, c.eval (encode a) = Part.map encode (f a) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  exact ⟨c,fun a => by rw [hc]; simp [encodek]⟩

theorem PR.program {u : X → U} {f : X → B} (h : PR u f) :
    ∃ c : Program, ∀ x, Prints c (u x) (f x) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨c,hc⟩ := program_of_part (f := fun u => Part.some (g u)) hg.to_comp
  exact ⟨c,fun x => by unfold Prints; rw [hc,he]; simp⟩

def pairInput (u : X → U) (a : X × W) := (u a.1,a.2)

theorem search [Inhabited W] {u : X → U} (ok : X → W → Prop) (out : X → W → B)
    (hc : Test (pairInput u) (fun p : X × W => ok p.1 p.2))
    (hv : PR (pairInput u) (fun p : X × W => out p.1 p.2)) :
    ∃ c : Program, ∀ x, (Halts c (u x) ↔ ∃ w, ok x w) ∧
      (Halts c (u x) → ∃ w, ok x w ∧ Prints c (u x) (out x w)) := by
  obtain ⟨P,hP,hc⟩ := hc
  obtain ⟨R,hR,hv⟩ := hv
  let d := fun n => (decode n : Option W).getD default
  have hd : Primrec d := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  let trial := fun a n => if P (a,d n) then some (R (a,d n)) else none
  have ht : Primrec₂ trial := by
    apply Primrec₂.mk
    have h : Primrec (fun p : U × ℕ => (p.1,d p.2)) := Primrec.fst.pair (hd.comp Primrec.snd)
    exact Primrec.ite (hP.comp h) (Primrec.option_some.comp (hR.comp h)) (Primrec.const _)
  obtain ⟨c,h⟩ := program_of_part (Partrec.rfindOpt ht.to_comp)
  refine ⟨c,fun x => ?_⟩
  have he : Halts c (u x) ↔ (Nat.rfindOpt (trial (u x))).Dom := by
    unfold Halts
    rw [h]
    rfl
  have hs : Halts c (u x) → ∃ w, ok x w ∧ Prints c (u x) (out x w) := by
    intro hh
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (he.mp hh)
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hb
    unfold trial at hn
    split at hn
    · rename_i hp
      have ht' := (hc (x,d n)).mp hp
      have hv' : b = out x (d n) := (Option.mem_some_iff.mp hn).symm.trans (hv (x,d n))
      refine ⟨_,ht',?_⟩
      unfold Prints
      rw [h,← hv']
      exact Part.mem_map _ hb
    · simp at hn
  refine ⟨⟨fun hh => (hs hh).imp (fun _ h => h.1),?_⟩,hs⟩
  rintro ⟨w,hw⟩
  apply he.mpr
  apply Nat.rfindOpt_dom.mpr
  refine ⟨encode w,R (u x,w),?_⟩
  have hp : P (u x,w) := (hc (x,w)).mpr hw
  simp [trial,d,hp]

theorem terminating [Inhabited W] {u : X → U} (ok : X → W → Prop) (out : X → W → B)
    (hc : Test (pairInput u) (fun p : X × W => ok p.1 p.2))
    (hv : PR (pairInput u) (fun p : X × W => out p.1 p.2))
    (complete : ∀ x, ∃ w, ok x w) :
    ∃ c : Program, ∀ x, ∃ w, ok x w ∧ Prints c (u x) (out x w) := by
  obtain ⟨c,hc⟩ := search ok out hc hv
  exact ⟨c,fun x => (hc x).2 ((hc x).1.mpr (complete x))⟩

end Alg
end Competing
