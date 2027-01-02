module
public import Solutions.Signal.Twice

/-! Uniform bounds for the recurring calibrated tests and a second-moment estimate for deterministic transmission discrepancies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Real Innovation Chance
variable {Ω : Type} {T L : ℕ} {μ : Chance Ω} {h : P.Admissible}
  {X : Ω → ℕ → Row m p b.N} {G : Screen m} {a : Bool} {B A₀ r : ℝ}

theorem uniform_view (hr : G.Repeats P.device L) (hl : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ a i j, |view G P.device a (i+1) j| ≤ B := by
  let f := fun z : Bool × Fin L × Node m p =>
    |view G P.device z.1 z.2.1.val z.2.2|
  obtain ⟨v,_,hv⟩ := exists_max_image univ f ⟨(false,⟨0,hl⟩,spare),mem_univ _⟩
  have hp : 0 ≤ f v := abs_nonneg _
  refine ⟨f v + 1,by positivity,?_⟩
  intro a i j
  rw [view,hr a (Nat.mod_modEq (i+1) L).symm]
  exact (hv (a,⟨_,Nat.mod_lt (i+1) hl⟩,j) (mem_univ _)).trans (by linarith)

theorem shorten (hx : Law h b μ T X) (ht : t ≤ T) : Law h b μ t X :=
  fun i hi => hx i (hi.trans_le ht)

theorem scale_test (f : Node m p → ℝ) (x y : Row m p b.N) (r : ℝ) :
    scaled P b (fun j => r * f j) x y = r * scaled P b f x y := by
  simp only [scaled,Innovation.project,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,
    mul_left_comm r]

theorem l2 (hx : Law h b μ T X) (ht : n*L ≤ T) (hl : 0 < L)
    (hg : ∀ i j, |view G P.device a (i+1) j| ≤ B)
    {g : ℕ → ℝ} (hf : ∀ i, i < n → |∑ j ∈ Ico i n, g j| ≤ A₀) :
    μ.E (fun z => (∑ j ∈ range n, g j * rawSum G P b (X z) a L (j+1)) ^ 2) ≤
      (n*L:ℕ) * (A₀*B)^2 := by
  let F := fun (i : ℕ) j => (∑ k ∈ Ico (i/L) n, g k) * view G P.device a (i+1) j
  have hw (i) (hi : i < n*L) (j) : |F i j| ≤ A₀*B := by
    unfold F;rw [abs_mul]
    have hv := hf _ ((Nat.div_lt_iff_lt_mul hl).mpr hi)
    exact mul_le_mul hv (hg _ _) (abs_nonneg _) ((abs_nonneg _).trans hv)
  have he (z) : (∑ j ∈ range n, g j * rawSum G P b (X z) a L (j+1)) =
      partialSum X (rawStep P b F) (n*L) z := by
    unfold rawSum
    rw [exchange hl]
    simp only [partialSum,rawStep,F,scale_test]
  simpa only [← he,sum_const,card_range,nsmul_eq_mul] using
    (shorten hx ht).l2 (F := F) (A := fun _ => A₀*B) hw

theorem rare (hx : Law h b μ T X) (ht : n*L ≤ T) (hl : 0 < L) (hn : 0 < n)
    (hg : ∀ i j, |view G P.device a (i+1) j| ≤ B)
    {g : ℕ → ℝ} (hf : ∀ i, i < n → |∑ j ∈ Ico i n, g j| ≤ A₀*n) (hr : 0 < r) :
    μ.pr (fun z => r * (n*√n) ≤ |∑ j ∈ range n, g j * rawSum G P b (X z) a L (j+1)|) ≤
      L * (A₀*B)^2/r^2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let f := fun z => ∑ j ∈ range n, g j * rawSum G P b (X z) a L (j+1)
  have hw := l2 hx ht hl hg hf
  refine le_trans (μ.markov (by positivity : 0 < (r * (n*√n))^2)
      (fun z => sq_nonneg (f z)) (fun z hz => by
        rw [← sq_abs (f z)];exact pow_le_pow_left₀ (by positivity) hz _)) ?_
  refine (div_le_div_of_nonneg_right hw (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [mul_pow r,mul_pow (n:ℝ),sq_sqrt hp.le]
  field_simp

theorem maximum (hx : Law h b μ T X) (ht : n*L ≤ T) (hn : 0 < n)
    (hg : ∀ i j, |view G P.device a (i+1) j| ≤ B) (hr : 0 < r) :
    μ.pr (fun z => ∃ l, l ≤ n ∧ r * √n ≤ |rawSum G P b (X z) a L l|) ≤
      L * B^2/r^2 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh := (shorten hx ht).maximal (F := fun i => view G P.device a (i+1))
    (fun i _ => hg i) (show 0 < r * √n by positivity)
  refine le_trans (μ.incl ?_) (hh.trans_eq ?_)
  · rintro z ⟨l,hl,hv⟩
    exact ⟨l*L,Nat.mul_le_mul_right _ hl,hv⟩
  push_cast
  rw [mul_pow r,sq_sqrt hp.le]
  field_simp

end Signal
end Competing
