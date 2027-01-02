/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.Extreme

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {ν μ : ℝ}

theorem passive_least (hD : D.Stochastic) (hR : D.Recurrent) (i : State d) :
    IsLeast {ν | D.optimalAction ν i false} (D.index i) := by
  obtain ⟨A,_,hA⟩ := constant_rule hD hR true
  obtain ⟨B,_,hB⟩ := constant_rule hD hR false
  have ne : {ν | D.optimalAction ν i false}.Nonempty :=
    ⟨B,(hB B le_rfl).1.action i⟩
  have hb : BddBelow {ν | D.optimalAction ν i false} := by
    refine ⟨-A,fun ν hν => ?_⟩
    by_contra! h
    exact (hA ν (by simp; linarith)).2 i hν
  exact ⟨(optimal_closed hD hR i false).csInf_mem ne hb,fun _ h => csInf_le hb h⟩

theorem passive_iff (hD : D.Stochastic) (hR : D.Recurrent) (hI : D.Indexable)
    (i : State d) (ν : ℝ) : D.optimalAction ν i false ↔ D.index i ≤ ν := by
  have h := passive_least hD hR i
  refine ⟨fun hf => h.2 hf,fun hv => ?_⟩
  rcases hv.eq_or_lt with he|hl
  · rw [← he]; exact h.1
  · exact hI _ _ hl _ h.1

theorem active_below (hD : D.Stochastic) (hR : D.Recurrent)
    (i : State d) (ν : ℝ) (hle : ν ≤ D.index i) : D.optimalAction ν i true := by
  have hh : Set.Iio (D.index i) ⊆ {μ | D.optimalAction μ i true} :=
    fun _ hμ => action_of_not (a := false) hD hR fun h =>
      (not_le.mpr hμ) ((passive_least hD hR i).2 h)
  have hc := closure_minimal hh (optimal_closed hD hR i true)
  rw [closure_Iio] at hc
  exact hc hle

theorem Standard.passive (h : D.Standard) (i : State d) (ν : ℝ) :
    D.optimalAction ν i false ↔ D.index i ≤ ν := passive_iff h.1 h.2.1 h.2.2.1 _ _

theorem Standard.active (h : D.Standard) (i : State d) (ν : ℝ) (hν : ν ≤ D.index i) :
    D.optimalAction ν i true := active_below h.1 h.2.1 _ _ hν

theorem Standard.slack (h : D.Standard) {i : State d} {a : Bool}
    (ha : D.optimalAction ν i a) : D.slack ν i a = 0 :=
  (slack_iff h.1 h.2.1 _ _ _).mpr ha

end Arm

end Competing
