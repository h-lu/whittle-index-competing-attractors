module
public import Solutions.Fixed.Separation
public import Solutions.Empirical.Quiet

/-! Select a common precision before the final reset probability. On good films all starts obey the comparison estimates. -/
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
open Scale Filter Colony
variable {n : ℕ} {L : Layout n} {w κ δ : ℚ}

theorem Kick.Tuned.height (h : Kick.Tuned L w κ δ) (i : Fin n) :
    82/10 ≤ ((L.board w δ).start i:ℝ) := by
  have ht := Rat.cast_le (K := ℝ) |>.mpr (h.room.start i)
  have hl := Rat.cast_lt (K := ℝ) |>.mpr (level_bounds i).1
  push_cast at ht hl
  linarith [h.cost,h.room.real,neg_le_abs (((L.board w δ).start i:ℝ) - level i)]

namespace Plant

structure Pilot (P : Plant S) (η r : ℝ) : Prop extends P.Experiment η r where
  precision : Empirical.weight P.n * η ≤ (P.δ:ℝ)/1000

namespace Pilot
variable {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
include h

theorem run {b : Budget} {T : ℕ} {z : Film (2*P.n) (memory P.n) b.N}
    (hb : b.alpha ∈ P.model.J.closed)
    (hz : Empirical.calm (P.B.table.make P.ε P.θ) P.κ η T z) :
    Empirical.Run P.B P.ε P.θ P.κ η b T z :=
  ⟨h.toExperiment.fit hb,h.precision,h.scene.rates.kappa.le,
    h.ready.tuned.near _ le_rfl,h.ready.tuned.narrow' _ (by
      have := Rat.cast_pos (K := ℝ) |>.mpr h.ready.tuned.error
      positivity) le_rfl,h.ready.tuned.height,hz⟩

theorem reliability : ∀ᶠ b in budgets P.model.J.closed, ∀ T : ℕ,
    (T:ℝ) ≤ E (2*waitRate P.κ P.ε) b.N →
      (reel h.scene.legal b.N T).pr (fun z => ¬Empirical.Run P.B P.ε P.θ P.κ η b T z) ≤
        E (-(3/2*waitRate P.κ P.ε)) b.N := by
  filter_upwards [budgets.quota _,(budgets.grow _).eventually h.scene.sizes] with b hb hs
  intro T ht
  exact (Chance.incl _ fun z => mt (h.run hb)).trans (Empirical.failure h.scene hs ht)

end Pilot
end Plant

theorem pilot : ∃ (I : Type) (_ : Fintype I) (S : Spec I) (P : Plant S) (η r : ℝ),
    P.Pilot η r ∧ Prepared P.model ∧ localStructure P.model := by
  obtain ⟨I,i,S,h⟩ := assemble
  let n := S.program.table.circuit.n
  have hw : 0 < Empirical.weight n := zero_lt_one.trans_le (Empirical.weight_one n)
  obtain ⟨P,η,r,_,_,_,he,_,H,hp,hl⟩ := choose_experiment h 1 (fun _ => 1) (fun _ _ => 1)
    (fun _ _ δ => (δ:ℝ)/1000 / Empirical.weight n) (fun _ _ _ _ => 1) zero_lt_one
    (by intros;exact zero_lt_one) (by intros;exact zero_lt_one)
    (fun _ _ _ ht => div_pos (div_pos (Rat.cast_pos.mpr ht.delta) (by norm_num)) hw)
    (by intros;exact zero_lt_one)
  exact ⟨I,i,S,P,η,r,⟨H,((lt_div_iff₀' hw).mp he).le⟩,hp,hl⟩

end Calendar
end Competing
