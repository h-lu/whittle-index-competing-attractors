module
public import Solutions.Chance.Maximum

/-! Complex-valued tests on a finite law, expressed via its real expectation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z : Type}

open Complex

def ce (μ : Chance X) (f : X → ℂ) :=
  (μ.E (fun x => (f x).re):ℂ) + μ.E (fun x => (f x).im) * I

variable (μ : Chance X)

theorem ce_congr {f g : X → ℂ} (h : ∀ x, f x = g x) : μ.ce f = μ.ce g :=
  congrArg _ (funext h)

theorem ce_expansion {s : Finset X} (h : ∀ f, μ.E f = ∑ x ∈ s, μ.pm x * f x) (f : X → ℂ) :
    μ.ce f = ∑ x ∈ s, (μ.pm x:ℂ) * f x := by
  rw [ce,h,h]
  simp only [ofReal_sum,ofReal_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [mul_assoc,← mul_add,re_add_im]

theorem ce_norm (f) : ‖μ.ce f‖ ≤ μ.E fun x => ‖f x‖ := by
  obtain ⟨s,h⟩ := μ.repr
  rw [ce_expansion μ h,h]
  exact (norm_sum_le ..).trans_eq <| sum_congr rfl fun x _ => by
    rw [Complex.norm_mul,norm_real,Real.norm_of_nonneg (μ.nonneg _)]

theorem ce_real (f : X → ℝ) : μ.ce (fun x => f x) = μ.E f := by simp [ce]
theorem ce_const (a : ℂ) : μ.ce (fun _ => a) = a := by simp [ce]
theorem ce_add (f g : X → ℂ) : μ.ce (fun x => f x + g x) = μ.ce f + μ.ce g := by
  simp only [ce,add_re,add_im,μ.add,ofReal_add];ring
theorem ce_sub (f g : X → ℂ) : μ.ce (fun x => f x - g x) = μ.ce f - μ.ce g := by
  simp only [ce,sub_re,sub_im,μ.sub,ofReal_sub];ring
theorem ce_mul (a : ℂ) (f : X → ℂ) : μ.ce (fun x => a * f x) = a * μ.ce f := by
  obtain ⟨s,h⟩ := μ.repr
  simp only [ce_expansion μ h,mul_sum,mul_left_comm a]
theorem ce_right (f : X → ℂ) (a : ℂ) : μ.ce (fun x => f x * a) = μ.ce f * a := by
  simp only [mul_comm _ a,ce_mul]

def wave (x : ℝ) := exp (x*I)
@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
@[simp] theorem wave_norm (x) : ‖wave x‖ = 1 := by simp [wave]
theorem wave_add (x y) : wave (x+y) = wave x * wave y := by simp [wave,add_mul,Complex.exp_add]

theorem bound_wave (f : X → ℝ) : ‖μ.ce (fun x => wave (f x))‖ ≤ 1 :=
  (μ.ce_norm _).trans (μ.upper fun _ => (wave_norm _).le)

variable {T s t n : ℕ} {μ : Chance X} {M : X → ℕ → Y} {K : ℕ → Y → Chance Y}

theorem Follows.condition (hf : Follows μ M K T) (ht : t < T) (G : X → Y → ℂ)
    (hg : Known M t G) :
    μ.ce (fun z => G z (M z (t+1))) = μ.ce (fun z => (K t (M z t)).ce (G z)) := by
  have h (g : ℂ → ℝ) : Known M t (fun z y => g (G z y)) := by
    intro z w he;dsimp only;rw [hg z w he]
  simp only [ce,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,
    sub_zero,add_zero,zero_add]
  rw [hf t ht _ (h re),hf t ht _ (h im)]

end Chance
end Competing
