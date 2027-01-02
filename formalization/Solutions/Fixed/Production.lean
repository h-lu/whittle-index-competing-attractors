module
public import Solutions.Fixed.Series

/-! Totality of the two successive searches before specializing the
precision. The static circuit and initialization are fixed. A request
only decreases the allowed reset and raises the minimum dyadic exponent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Competing.Calendar.Discovery
open Assembly Candidate
variable {I : Type} [Fintype I] {S : Spec I}
variable {w κ δ η r b : ℚ}

theorem relax {Y : Type} [Fintype Y] {V : Logic.Table Y} {s : ℕ} {t : Find.Ticket}
    (h : Find.Valid V w δ b s t) (hb : 0 < b) : Find.Valid V w δ b 0 t := by
  obtain ⟨he,h₁,h₂,h₃,h₄,_,h₅⟩ := h
  refine ⟨?_,h₁,h₂,h₃,h₄,Nat.zero_le _,h₅⟩
  have ht : Find.charge b s ≤ b :=
    div_le_self hb.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  simpa [Find.charge] using he.trans_le ht

def Output (S : Spec I) (w b η r : ℚ) (c : Program) (s : ℕ) : Prop :=
  ∃ P : Plant S, P.w = w ∧ P.ε < Find.charge b s ∧ s ≤ P.h ∧
    P.Pilot η r ∧ Prepared P.model ∧ localStructure P.model ∧ Prints c s P.model.code

theorem produce (a : Accurate S) (h : Bounds S.program.table.circuit.layout w κ δ η r b) :
    ∃ c : Program, ∀ s : ℕ, Output S w b η r c s := by
  let V := S.program.table
  obtain ⟨p,hp⟩ := Find.producer V S.rest S.program.gains h.tuned h.pos
  choose t ht he using hp
  have hv := fun s => relax (ht s) h.pos
  let C := fun s => Find.result V S.rest w δ (t s)
  have hh : ∀ s, Prepared (C s) := fun s =>
    Find.prepared S.program.gains S.quiet S.decay h.tuned (hv s) (at_zero (he s))
  obtain ⟨c,hc⟩ := inner (C := C) he hh
  refine ⟨c,fun s => ?_⟩
  obtain ⟨J,hp,hh,hl⟩ := hc s
  let P : Plant S := ⟨w,κ,δ,b,t s,J⟩
  have hr : P.Ready := ⟨a,h.tuned,hv s⟩
  have hu : P.ε < b := by simpa [Find.charge] using (hv s).1
  refine ⟨P,rfl,(ht s).1,(ht s).2.2.2.2.2.1,?_,hh,hl,hp⟩
  exact ⟨⟨hr,⟨hr.built,h.rates P.ε hr.built.slow.pos hu,h.small,
    by simpa using (Rat.cast_le (K := ℝ)).mpr h.one⟩⟩,h.precise⟩

theorem total (a : Accurate S) :
    ∃ w b η r : ℚ, 0 < w ∧ 0 < b ∧ ∃ c : Program, ∀ s : ℕ, Output S w b η r c s := by
  have h := start S.program.table.circuit.layout
  exact ⟨_,_,_,_,h.tuned.width,h.pos,produce a h⟩

end Competing.Calendar.Discovery
