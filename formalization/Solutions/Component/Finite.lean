module
public import Solutions.Component.Rebuild

/-! Reduction of both chain assertions to an inventory of actual
logical rows. This reduction is on the full parameter band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {κ : ℚ}

theorem scene (hw : Kick.Tuned C.layout w κ δ) (hb : (C.layout.board w δ).Built ε θ)
    (hq : inBand δ ε q) (hx : ((C.rig w δ ε θ).arm v).real.chain q x) :
    ∃ R : Scene C.layout w δ ε θ v q, x ∈ R.S := by
  obtain ⟨S,hs,hx⟩ := hx.component (hb.legal.stochastic v) (period C.n)
  exact ⟨⟨(κ,S),hw,hb,hq,hs⟩,hx⟩

namespace inventory
variable (h : C.inventory w δ ε θ v q)
include h

theorem rigid (R : Scene C.layout w δ ε θ v q) : R.Rigid := by
  obtain ⟨_,_,hr⟩ := h
  intro t ht x hx y hy
  obtain ⟨_,_,hz⟩ := hr R t ht
  exact (hz x hx).trans (hz y hy).symm

theorem codes (ha : C.Response a) :
    (Set.range (fun R : Scene C.layout w δ ε θ v q => R.code)).Finite := by
  obtain ⟨A,hA,h⟩ := h
  let M : Set ℝ := {0,middle δ ((C.rig w δ ε θ).β q),1}
  have hm : M.Finite := by unfold M;simp
  refine (Set.Finite.pi (ι := Fin (period C.n)) (fun _ => hm.prod (hA.insert 0))).subset ?_
  rintro _ ⟨R,rfl⟩ i _
  refine ⟨R.levels ha i.val,?_⟩
  change R.stored i.val ∈ insert 0 A
  by_cases hh : R.Live i.val
  · obtain ⟨z,hz,hz'⟩ := h R _ hh
    rw [Scene.stored,ite_eq_left hh,hz' _ R.comp.nonempty.choose_spec]
    exact Set.mem_insert_of_mem _ hz
  rw [Scene.stored,ite_eq_right hh];exact Set.mem_insert 0 _

variable (ha : C.Response a) (hp : C.ext C.inp = false) (hc : C.NoCrossSelf)
include ha hp hc

theorem unique {R T : Scene C.layout w δ ε θ v q} (hx : x ∈ R.S) (hu : u ∈ T.S)
    (he : R.code = T.code) : x = u :=
  (Scene.match_of_code ha (h.rigid R) (h.rigid T) he).same ha hp hc
    (h.rigid R) (h.rigid T) hx hu

variable (hw : Kick.Tuned C.layout w κ δ) (hb : (C.layout.board w δ).Built ε θ)
    (hq : inBand δ ε q)
include hw hb hq

theorem finite : ((C.rig w δ ε θ).arm v).real.finiteChain q := by
  let f (R : Scene C.layout w δ ε θ v q) := R.code
  let g (k : Fin (period C.n) → ℝ × (X → ℝ)) :=
    {x | ∃ R : Scene C.layout w δ ε θ v q, f R = k ∧ x ∈ R.S}
  have hsub (k) : (g k).Subsingleton := by
    rintro x ⟨R,hR,hx⟩ u ⟨T,hT,hu⟩
    exact h.unique ha hp hc hx hu (hR.trans hT.symm)
  refine ((h.codes ha).biUnion (t := g) fun k _ => (hsub k).finite).subset ?_
  intro x hx
  obtain ⟨R,hx⟩ := scene hw hb hq hx
  exact Set.mem_iUnion₂.mpr ⟨f R,⟨R,rfl⟩,R,rfl,hx⟩

theorem characterize (x) :
    let D := ((C.rig w δ ε θ).arm v).real
    D.chain q x ↔ simplex x ∧ (D.fluid q)^[period C.n] x = x := by
  constructor
  · intro hx
    obtain ⟨R,hx'⟩ := scene hw hb hq hx
    exact ⟨hx.1,h.unique ha hp hc (R.comp.maps hx') hx' rfl⟩
  rintro ⟨hs,he⟩
  obtain ⟨_,hp⟩ := Arm.period_of_return hs (length_pos C.n) he
  exact hp.chain (hb.legal.stochastic v)

end inventory
end Circuit
end Competing.Calendar
