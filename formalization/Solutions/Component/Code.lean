module
public import Solutions.Component.Logical

/-! A descriptor records one activation per residue and a logical
row only on the live pair. The inventory predicate will be
discharged from the logical table at a fixed quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

open scoped Classical
namespace Scene
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)


def Rigid : Prop := ∀ t, R.Live t → ∀ x ∈ R.S, ∀ y ∈ R.S, R.act x t = R.act y t
def stored (t : ℕ) := if R.Live t then R.act R.comp.nonempty.choose t else 0
def code (r : Fin (period C.n)) := (R.mark r.val,R.stored r.val)

theorem stored_eq (hr : R.Rigid) (hx : x ∈ R.S) (ht : R.Side t) :
    R.stored t = R.act x t := by
  by_cases hh : R.Live t
  · rw [stored,ite_eq_left hh]
    exact hr t hh _ R.comp.nonempty.choose_spec _ hx
  rw [stored,ite_eq_right hh,R.off hx ht hh]

theorem stored_mod (hr : R.Rigid) (he : s ≡ t [MOD period C.n]) :
    R.stored s = R.stored t := by
  by_cases h : R.Live s
  · obtain ⟨x,hx,hz⟩ := R.align_act R.comp.nonempty.choose_spec he
    rw [R.stored_eq hr hx (R.side ((R.live_iff he).mp h)),hz,stored,ite_eq_left h]
  have h' := mt (R.live_iff he).mpr h
  rw [stored,stored,ite_eq_right h,ite_eq_right h']

theorem decode (ha : C.Response a) (hr : R.Rigid) (t) :
    R.code ⟨t%period C.n,Nat.mod_lt _ (length_pos _)⟩ = (R.mark t,R.stored t) := by
  unfold code
  dsimp only
  rw [R.same ha (Nat.mod_modEq ..),R.stored_mod hr (Nat.mod_modEq ..)]

variable {R} {T : Scene C.layout w δ ε θ v q}

def Match (R T : Scene C.layout w δ ε θ v q) : Prop :=
  ∀ t, R.mark t = T.mark t ∧ R.stored t = T.stored t

theorem Match.symm (h : R.Match T) : T.Match R := fun t => ⟨(h t).1.symm,(h t).2.symm⟩

theorem Match.live (h : R.Match T) (t) : R.Live t ↔ T.Live t := by
  rw [R.mark_live,T.mark_live,(h t).1]

theorem match_of_code (ha : C.Response a) (h : R.Rigid) (g : T.Rigid) (he : R.code = T.code) :
    R.Match T := by
  intro r
  have hh := (R.decode ha h r).symm
  rw [he,T.decode ha g] at hh
  exact Prod.mk.inj hh

theorem Match.side (h : R.Match T) (ht : R.Side t) : T.Side t := by
  obtain ⟨b,hb,hb'⟩ := ht
  exact ⟨b,(h.live b).mp hb,hb'⟩

theorem Match.act (h : R.Match T) (hr : R.Rigid) (hg : T.Rigid)
    (hx : x ∈ R.S) (hu : u ∈ T.S) (ht : R.Side t) : R.act x t = T.act u t := by
  rw [← R.stored_eq hr hx ht,← T.stored_eq hg hu (h.side ht),(h t).2]

end Scene

namespace Circuit
variable {X : Type} [Fintype X] (C : Circuit X)

def inventory (w δ ε : ℚ) (θ : Trim C.n) (v : Values C.n) (q : ℝ) : Prop :=
  ∃ A : Set (X → ℝ), A.Finite ∧ ∀ R : Scene C.layout w δ ε θ v q,
    ∀ t, R.Live t → ∃ z ∈ A, ∀ x ∈ R.S, R.act x t = z

end Circuit
end Competing.Calendar
