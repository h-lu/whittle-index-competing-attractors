module
public import Solutions.Fixed.Plant

/-! Discharge all parameters through the two intervals. This choice
can be made below arbitrary further positive bounds in order. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}

theorem selectBelow (h : Accurate S) (x : ℚ) (y : ℚ → ℚ) (z : ℚ → ℚ → ℚ)
    (b : ℚ → ℚ → ℚ → ℚ) (hx : 0 < x) (hy : ∀ w, 0 < w → 0 < y w)
    (hz : ∀ w κ, 0 < w → 0 < κ → 0 < z w κ)
    (hb : ∀ w κ δ, Kick.Tuned S.program.table.circuit.layout w κ δ → 0 < b w κ δ) :
    ∃ P : Plant S, P.w < x ∧ P.κ < y P.w ∧ P.δ < z P.w P.κ ∧ P.ε < b P.w P.κ P.δ ∧
      P.Ready ∧ Prepared P.model ∧ localStructure P.model := by
  let L := S.program.table.circuit.layout
  let w := reduce L.cap (min x (Kick.bound L))
  obtain ⟨hw,hw',hw''⟩ := reduced L.cap_pos (lt_min hx (Kick.bound_pos L))
  let κ := reduce (kmax S.program.table.circuit.n w) (y w)
  obtain ⟨hk,hk',hk''⟩ := reduced (kmax_pos S.program.table.circuit.n hw) (hy w hw)
  let δ := reduce (dmax w κ) (z w κ)
  obtain ⟨hd,hd',hd''⟩ := reduced (dmax_pos hw hk) (hz w κ hw hk)
  have ht : Kick.Tuned L w κ δ := ⟨⟨hw,hw',hk,hk',hd,hd'⟩,(lt_min_iff.mp hw'').2⟩
  obtain ⟨P,h₁,h₂,h₃,h₄,H⟩ := Plant.chosen h ht (hb _ _ _ ht)
  refine ⟨P,?_,?_,?_,?_,H⟩
  · rw [h₁];exact (lt_min_iff.mp hw'').1
  · rw [h₁,h₂];exact hk''
  · rw [h₁,h₂,h₃];exact hd''
  · rw [h₁,h₂,h₃];exact h₄

theorem static : ∃ (I : Type) (_ : Fintype I) (S : Spec I) (P : Plant S),
    P.Ready ∧ Prepared P.model ∧ localStructure P.model := by
  obtain ⟨I,i,S,h⟩ := assemble
  obtain ⟨P,_,_,_,_,H⟩ := selectBelow h 1 (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1)
    zero_lt_one (by intros;exact zero_lt_one) (by intros;exact zero_lt_one)
    (by intros;exact zero_lt_one)
  exact ⟨I,i,S,P,H⟩

theorem deterministic : ∃ d, ∃ C : Construction d, transferData C ∧ transferDynamics C ∧
    (∃ c, permanentComparison C C.J.closed C.Vstar c) ∧ localStructure C ∧
    profileLaw C ∧ prices C ∧ regions C ∧ Candidate.pulse C ∧ C.allEntrances ∧ C.swapLands := by
  obtain ⟨_,_,_,P,hr,h,hl⟩ := static
  exact ⟨_,P.model,h.data,h.dynamics,h.comparison,hl,h.profile,h.prices,h.regions,h.pulse,
    h.entrances,hr.swap⟩

end Calendar
end Competing
