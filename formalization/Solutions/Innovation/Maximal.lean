module
public import Solutions.Innovation.Tilt
public import Solutions.Chance.Maximum

/-! Maximal and deterministic-weight estimates for the true and the auxiliary experiments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical
namespace Innovation
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

variable {Ω : Type} {T : ℕ} {μ : Chance Ω} {h : P.Admissible} {X : Ω → ℕ → Row m p b.N}

open Real Chance
variable {c r B : ℝ} {v : ℕ → ℝ} {F : ℕ → Node m p → ℝ} {A : ℕ → ℝ}

def rawStep (P : Plan m p) (b : Budget) (F : ℕ → Node m p → ℝ) (i : ℕ) :=
  scaled P b (F i)

def adjusted (P : Plan m p) (b : Budget) (v : ℕ → ℝ) (F : ℕ → Node m p → ℝ)
    (i : ℕ) (x y : Row m p b.N) :=
  scaled P b (F i) x y - v i * increment (F i)

theorem Law.follows (hx : Law h b μ T X) : Follows μ X (chain h b) T := hx

theorem stationary (hc : Margin h c) (hr : |0 / √b.N| ≤ c) (x : Row m p b.N) :
    (push hc hr x).law = next h x (take b.K x) := by
  apply Chance.ext
  intro f
  rw [Density.eval]
  apply Chance.congr
  intro y
  change (∏ j : Fin b.N, (1 + 0/√b.N * _)) * _ = _
  simp

theorem centered_raw (h : P.Admissible) (hF : ∀ i, i < T → ∀ j, |F i j| ≤ A i) :
    Centered (chain h b) (rawStep P b F) (fun i => A i ^ 2) T := by
  obtain ⟨c,hp,hc⟩ := room h
  have hz : |0 / √b.N| ≤ c := by simpa using hp.le
  refine ⟨fun i _ x => centered h b x (F i),?_⟩
  intro i hi x
  simpa only [stationary hc hz,drift,zero_mul,sub_zero] using! variance hc hz x (hF i hi)

theorem centered_shift (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c)
    (hF : ∀ i, i < T → ∀ j, |F i j| ≤ A i) :
    Centered (fun i x => (push hc (hv i) x).law) (adjusted P b v F) (fun i => A i ^ 2) T := by
  constructor
  · intro i hi x
    unfold adjusted
    rw [Chance.sub,mean,Chance.const,sub_self]
  intro i hi x
  simpa only [drift] using! variance hc (hv i) x (hF i hi)

theorem Law.maximal (hx : Law h b μ T X) (hF : ∀ i, i < T → ∀ j, |F i j| ≤ B) (hr : 0 < r) :
    μ.pr (fun z => ∃ t, t ≤ T ∧ r ≤ |partialSum X (rawStep P b F) t z|) ≤ T * B^2 / r^2 := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    hx.follows.maximal (centered_raw h (A := fun _ => B) hF) hr

theorem Law.l2 (hx : Law h b μ T X) (hF : ∀ i, i < T → ∀ j, |F i j| ≤ A i) :
    μ.E (fun z => partialSum X (rawStep P b F) T z ^ 2) ≤ ∑ i ∈ range T, A i ^ 2 :=
  hx.follows.variance (centered_raw h hF)

theorem tilted_maximal (hx : Law h b μ T X) (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c)
    (hF : ∀ i, i < T → ∀ j, |F i j| ≤ B) (hr : 0 < r) :
    (tilt hx hc hv).law.pr (fun z => ∃ t, t ≤ T ∧ r ≤ |partialSum X (adjusted P b v F) t z|) ≤
       T * B^2 / r^2 := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (perturbed hx hc hv).maximal (centered_shift hc hv (A := fun _ => B) hF) hr

open Concentration in
theorem tilted_small (hx : Law h b μ T X) (hc : Margin h c) (hv : ∀ i, |v i / √b.N| ≤ c)
    (hb : ∀ i, i < T → |v i| ≤ B) (he : 0 ≤ η) :
    (tilt hx hc hv).law.pr (fun z => ¬Small P b T η (X z)) ≤
      (exp (T*(2/c*B^2)) + T * bound (size m p))/2 /
        exp (Concentration.rate (size m p)*b.N*η^2/2) := by
  apply Density.rare _ (price hx hc hv hb)
  rw [mul_div_assoc]
  exact hx.small he

end Innovation
end Competing
