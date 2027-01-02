module
public import Solutions.Gaussian.Taylor

/-! Replace adaptive characteristic factors, retaining the expected absolute covariance mismatch at each date. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z : Type}

open Complex

variable {T s t n : ℕ} {μ : Chance X} {M : X → ℕ → Y} {K : ℕ → Y → Chance Y}

variable {g : ℕ → Y → Y → ℝ} {a : ℕ → ℝ}

def term (μ : Chance X) (M : X → ℕ → Y) (K : ℕ → Y → Chance Y)
    (g : ℕ → Y → Y → ℝ) (a : ℕ → ℝ) (i : ℕ) :=
  μ.E fun z => (4+Real.exp 1)*(K i (M z i)).E (fun y => |g i (M z i) y|^3) +
    |(K i (M z i)).E (fun y => g i (M z i) y ^ 2)-a i| + (a i)^2

def transform (μ : Chance X) (M : X → ℕ → Y) (g : ℕ → Y → Y → ℝ) (t : ℕ) :=
  μ.ce fun z => wave (partialSum M g t z)

namespace Follows
variable (hf : Follows μ M K T)
include hf

theorem factor_step (ht : t < T) (hz : ∀ y, (K t y).E (g t y) = 0) (ha : 0 ≤ a t) :
    ‖transform μ M g (t+1) - transform μ M g t * factorAt (a t)‖ ≤ term μ M K g a t := by
  let G := fun z y => wave (partialSum M g t z) * wave (g t (M z t) y)
  have ho : Known M t G := by
    intro z w he
    dsimp only [G];rw [prefix_known le_rfl z w he,he t le_rfl]
  have he : transform μ M g (t+1) = μ.ce (fun z => (K t (M z t)).ce (G z)) := by
    rw [← hf.condition ht G ho,transform]
    simp only [G,partial_succ,wave_add]
  rw [he,transform,← ce_right,← ce_sub]
  refine (μ.ce_norm _).trans (μ.mono fun z => ?_)
  dsimp only [G]
  rw [ce_mul,← mul_sub,Complex.norm_mul,wave_norm,one_mul]
  exact single_factor _ (hz _) ha

theorem approximate (hz : ∀ i, i < T → ∀ y, (K i y).E (g i y) = 0)
    (ha : ∀ i, i < T → 0 ≤ a i) :
    ‖transform μ M g T - factorAt (∑ i ∈ range T, a i)‖ ≤
      ∑ i ∈ range T, term μ M K g a i := by
  suffices ∀ t, t ≤ T → ‖transform μ M g t - factorAt (∑ i ∈ range t, a i)‖ ≤
      ∑ i ∈ range t, term μ M K g a i from this T le_rfl
  intro t ht
  induction t with
  | zero => simp [transform,partialSum,factorAt,ce_const]
  | succ i ih =>
    have he (x y) : factorAt (x+y) = factorAt x * factorAt y := by
      rw [factorAt,add_div,neg_add,Real.exp_add,ofReal_mul];rfl
    rw [sum_range_succ,sum_range_succ,he,add_comm (∑ _ ∈ range i, _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (transform μ M g i * factorAt (a i)) _).trans
      (add_le_add (hf.factor_step ht (hz i ht) (ha i ht)) ?_)
    rw [← sub_mul,Complex.norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (factor_norm (ha i ht))).trans (ih (by omega))
end Follows

end Chance
end Competing
