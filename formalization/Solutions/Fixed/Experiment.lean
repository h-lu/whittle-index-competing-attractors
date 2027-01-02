module
public import Solutions.Fixed.Choose

/-! Choose one physical instance simultaneously for the deterministic conclusions and the crossing estimates. -/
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
open Scale Island
namespace Plant

structure Experiment (P : Plant S) (η r : ℝ) : Prop where
  ready : P.Ready
  scene : Island.Scene P.B P.ε P.θ P.κ η r

end Plant

theorem choose_experiment (h : Accurate S) (x : ℚ) (y : ℚ → ℚ) (z : ℚ → ℚ → ℚ)
    (u : ℚ → ℚ → ℚ → ℝ) (v : ℚ → ℚ → ℚ → ℝ → ℚ)
    (hx : 0 < x) (hy : ∀ w, 0 < w → 0 < y w)
    (hz : ∀ w κ, 0 < w → 0 < κ → 0 < z w κ)
    (hu : ∀ w κ δ, Kick.Tuned S.program.table.circuit.layout w κ δ → 0 < u w κ δ)
    (hv : ∀ w κ δ η, Kick.Tuned S.program.table.circuit.layout w κ δ → 0 < η → 0 < v w κ δ η) :
    ∃ (P : Plant S) (η r : ℝ), P.w < x ∧ P.κ < y P.w ∧ P.δ < z P.w P.κ ∧
      η < u P.w P.κ P.δ ∧ P.ε < v P.w P.κ P.δ η ∧
      P.Experiment η r ∧ Prepared P.model ∧ localStructure P.model := by
  let C := S.program.table.circuit
  obtain ⟨w,κ,δ,ht,hw,hk,hd,hκ,hδ⟩ := tuned_below C.layout hx y hy z hz
  have he : (δ:ℝ) ∈ Set.Ioo (0:ℝ) (1/10000) :=
    (ht.room.ready S.program.table.valid.layout_valid).delta
  obtain ⟨η,r,hpos,hle,hsm,b,hb,hr⟩ := thresholds C.n he
    (lt_min_iff.mp ht.small).2 hδ (hu _ _ _ ht)
  obtain ⟨P,h₁,h₂,h₃,h₄,H,hp,hl⟩ :=
    Plant.chosen h ht (lt_min hb (hv _ _ _ η ht hpos))
  refine ⟨P,η,r,?_,?_,?_,?_,?_,⟨H,⟨H.built,?_,?_,?_⟩⟩,hp,hl⟩
  · rwa [h₁]
  · rwa [h₁,h₂]
  · rwa [h₁,h₂,h₃]
  · rwa [h₁,h₂,h₃]
  · rw [h₁,h₂,h₃];exact (lt_min_iff.mp h₄).2
  · change Rates C.n P.δ P.κ P.ε η r
    rw [h₂,h₃]
    exact hr _ H.built.slow.pos (lt_min_iff.mp h₄).1
  · change η ≤ (P.δ:ℝ)/1000
    rwa [h₃]
  rw [h₂];exact_mod_cast hκ

theorem experiment : ∃ (I : Type) (_ : Fintype I) (S : Spec I) (P : Plant S) (η r : ℝ),
    P.Experiment η r ∧ Prepared P.model ∧ localStructure P.model := by
  obtain ⟨I,i,S,h⟩ := assemble
  obtain ⟨P,η,r,_,_,_,_,_,H⟩ := choose_experiment h 1 (fun _ => 1) (fun _ _ => 1)
    (fun _ _ _ => 1) (fun _ _ _ _ => 1) zero_lt_one (by intros;exact zero_lt_one)
    (by intros;exact zero_lt_one) (by intros;exact zero_lt_one) (by intros;exact zero_lt_one)
  exact ⟨I,i,S,P,η,r,H⟩

end Calendar
end Competing
