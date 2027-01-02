module
public import Solutions.Gaussian.Margin
public import Solutions.Gaussian.Normal

/-! Both signs of the comparison under a weak limit. A vanishing exceptional probability may include arbitrary future conditions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
namespace Gauss
variable {S : Mat 2} {u : ℝ} {k : ℕ} {C : Construction k}

variable {Ω : ℕ → Type} {μ : ∀ i, Chance (Ω i)} {Z : ∀ i, Ω i → V 2}
  {A : ∀ i, Ω i → Prop} {g : V 2 → ℝ} {ρ : ProbabilityMeasure (V 2)} {p : ℝ}

def Ensures (μ : ∀ i, Chance (Ω i)) (Z : ∀ i, Ω i → V 2)
    (g : V 2 → ℝ) (A : ∀ i, Ω i → Prop) :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    (μ i).pr (fun z => δ < g (Z i z) ∧ ¬A i z) ≤ ε

theorem sign_lower (h : Tendsto (fun i => (μ i).distribution (Z i)) atTop (𝓝 ρ))
    (hg : Continuous g) (he : Ensures μ Z g A)
    (hp : p < (ρ : Measure (V 2)).real {x | 0 < g x}) :
    ∀ᶠ i in atTop, p < (μ i).pr (A i) := by
  obtain ⟨q,hq,hu⟩ := exists_between hp
  obtain ⟨δ,hδ,hd⟩ := choose_margin h hg hu
  filter_upwards [hd,he δ hδ (q-p) (by linarith)] with i hi hx
  rw [Chance.event _ _ (robust_open hg _).measurableSet] at hi
  have hc : (μ i).pr (fun z => Z i z ∈ robust g δ) ≤
      (μ i).pr (A i) + (μ i).pr (fun z => δ < g (Z i z) ∧ ¬A i z) := by
    apply Chance.cover
    intro z hz
    exact or_iff_not_imp_left.mpr fun hn =>
      ⟨lt_of_le_of_lt (le_mul_of_one_le_right hδ.le (le_add_of_nonneg_right (norm_nonneg _))) hz,hn⟩
  linarith

theorem select (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun i => (μ i).distribution (Z i)) atTop
      (𝓝 (Innovation.Trial.gaussian C.sigma)))
    (h₁ : Ensures μ Z (lead u) A)
    (h₀ : Ensures μ Z (fun x => -lead u x) (fun i z => ¬A i z)) :
    Tendsto (fun i => (μ i).pr (A i)) atTop (𝓝 (C.selectProb u)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact sign_lower h (lead_cont u) h₁ (ha.trans_eq (costly C u).symm)
  intro a ha
  have hp : 1-a < (multivariateGaussian 0 C.sigma).real {x | 0 < -lead u x} := by
    rw [returns hs hu];linarith
  filter_upwards [sign_lower h (lead_cont u).neg h₀ hp] with i hi
  rw [Chance.compl] at hi
  linarith

theorem certain (hs : C.sigma.PosDef) (hu : u ∈ Icc (0:ℝ) 1)
    {D : ∀ i, Ω i → Prop}
    (h : Tendsto (fun i => (μ i).distribution (Z i)) atTop
      (𝓝 (Innovation.Trial.gaussian C.sigma)))
    (h₁ : Ensures μ Z (lead u) A)
    (h₀ : Ensures μ Z (fun x => -lead u x) D)
    (hd : ∀ᶠ i in atTop, ∀ z, A i z → ¬D i z) :
    Tendsto (fun i => (μ i).pr (A i)) atTop (𝓝 (C.selectProb u)) ∧
    Tendsto (fun i => (μ i).pr (D i)) atTop (𝓝 (1-C.selectProb u)) := by
  have he : Ensures μ Z (fun x => -lead u x) (fun i z => ¬A i z) := by
    intro δ hδ ε hε
    filter_upwards [hd,h₀ δ hδ ε hε] with i hi hi'
    exact ((μ i).incl (fun z hz => ⟨hz.1,hi z (not_not.mp hz.2)⟩)).trans hi'
  have hf := select hs hu h h₁ he
  refine ⟨hf,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    exact sign_lower h (lead_cont u).neg h₀ (ha.trans_eq (returns hs hu).symm)
  intro a ha
  filter_upwards [hd,(hf.const_sub 1).eventually_lt_const ha] with i hi hi'
  have hc := (μ i).incl (p := D i) (q := fun z => ¬A i z) fun z hz hx => hi z hx hz
  rw [Chance.compl] at hc
  exact hc.trans_lt hi'

end Gauss
end Competing
