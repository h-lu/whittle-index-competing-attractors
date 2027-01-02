/-
Adapted from Haibo Lu, Whittle singular equilibrium (2026), Apache-2.0.
See licenses/Whittle-NOTICE.txt, licenses/Whittle-Apache-2.0.txt and reports/reuse.tsv.
Changes for competing attractors: selected excerpts, imports, namespaces and names.
-/
module
public import Solutions.Reuse.LPEnvelope

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Competing

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d}

theorem relaxed_concave (hD : D.Stochastic) (hR : D.Recurrent) :
    ConcaveOn ℝ (Set.Icc 0 1) D.relaxed := by
  refine ⟨convex_Icc _ _,?_⟩
  intro α hα β hβ s t hs ht hst
  obtain ⟨z,hz,he⟩ := lp_attained hD hR hα
  obtain ⟨y,hy,hg⟩ := lp_attained hD hR hβ
  simp only [smul_eq_mul,← he,← hg,← payoff_combo]
  exact payoff_le_relaxed (hz.combo hy hs ht hst)

theorem relaxed_lipschitz (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ L : ℝ, 0 < L ∧ ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ β ∈ Set.Icc (0:ℝ) 1,
      |D.relaxed α - D.relaxed β| ≤ L * |α - β| := by
  obtain ⟨n,a,b,h⟩ := finite_lines hD hR
  let L := 1 + ∑ i, |a i|
  have hh (α) (hα : α ∈ Set.Icc (0:ℝ) 1) (β) (hβ : β ∈ Set.Icc (0:ℝ) 1) :
      D.relaxed α - D.relaxed β ≤ L * |α - β| := by
    obtain ⟨i,he⟩ := (h β hβ).1
    have hu := (h α hα).2 (Set.mem_range_self i)
    have hi : |a i| ≤ L := (single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (lt_one_add _).le
    calc
      _ ≤ a i * α + b i - (a i * β + b i) := sub_le_sub hu he.le
      _ = a i * (α - β) := by ring
      _ ≤ |a i * (α - β)| := le_abs_self _
      _ ≤ L * |α - β| := by rw [abs_mul]; gcongr
  refine ⟨L,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _),
    fun α hα β hβ => abs_sub_le_iff.mpr ⟨hh α hα β hβ,?_⟩⟩
  rw [abs_sub_comm]
  exact hh β hβ α hα

end Arm

end Competing
