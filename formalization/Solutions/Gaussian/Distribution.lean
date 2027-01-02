module
public import Solutions.Gaussian.Tests
public import Solutions.Reuse.FiniteLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Identify the finite test convention with Mathlib's probability measures, including singleton masses, events and characteristic functions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z : Type}

open Complex


open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def supportSet (μ : Chance X) := μ.repr.choose

theorem supportSum (μ : Chance X) (f) :
    μ.E f = ∑ x ∈ μ.supportSet, μ.pm x * f x := μ.repr.choose_spec f

theorem pm_zero (μ : Chance X) {x} (hx : x ∉ μ.supportSet) : μ.pm x = 0 := by
  rw [pm,μ.supportSum]
  exact sum_eq_zero fun y hy => by rw [ite_eq_right (show y ≠ x from fun he => hx (he ▸ hy)),mul_zero]

def pmf (μ : Chance X) : PMF X :=
  lawOn μ.supportSet μ.pm μ.nonneg
    (by simpa using (μ.supportSum _).symm.trans μ.one) (fun _ hx => μ.pm_zero hx)

theorem supported (μ : Chance X) : OnSet μ.pmf μ.supportSet := by
  intro x hx
  by_contra he
  have hh : (μ.pmf x).toReal = 0 := (lawOn_real ..).trans (μ.pm_zero he)
  exact (pmf_real_pos.mpr hx).ne' hh

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

def distribution (μ : Chance X) (f : X → Y) : ProbabilityMeasure Y :=
  ⟨(μ.map f).pmf.toMeasure,inferInstance⟩

theorem event (μ : Chance X) (f : X → Y) {s : Set Y} (hs : MeasurableSet s) :
    (μ.distribution f : Measure Y).real s = μ.pr (fun x => f x ∈ s) := by
  let ν := μ.map f
  change ν.pmf.toMeasure.real s = _
  rw [ν.supported.event _ hs]
  have he : μ.pr (fun x => f x ∈ s) = ν.E (fun y => ind (y ∈ s)) := rfl
  rw [he,ν.supportSum]
  simp only [pmf,lawOn_real]
  exact sum_congr rfl fun y _ => by by_cases h : y ∈ s <;> simp [h]

theorem complex_test (μ : Chance X) (f : X → Y) (g : Y → ℂ) :
    ∫ y, g y ∂(μ.distribution f : Measure Y) = μ.ce (fun x => g (f x)) := by
  let ν := μ.map f
  change ∫ y, g y ∂ν.pmf.toMeasure = ν.ce g
  rw [ν.supported.integral,ν.ce_expansion ν.supportSum]
  simp [pmf,Complex.real_smul]

theorem char {d : ℕ} (μ : Chance X) (f : X → V d) (u : V d) :
    charFun (μ.distribution f : Measure (V d)) u = μ.ce (fun x => wave ⟪f x,u⟫) := by
  rw [charFun_apply,complex_test];rfl

end Chance
end Competing
