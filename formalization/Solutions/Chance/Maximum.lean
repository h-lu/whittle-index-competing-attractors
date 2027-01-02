module
public import Solutions.Chance.Path
public import Solutions.Chance.Chernoff

/-! A finite maximal inequality for centered adaptive sums via a quadratic stopped at the first absolute crossing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing
namespace Chance
variable {X Y Z I J : Type}

variable {T s t n : ℕ} {μ : Chance X} {M : X → ℕ → Y} {K : ℕ → Y → Chance Y}

variable {g : ℕ → Y → Y → ℝ} {B : ℕ → ℝ} {a : ℝ}

def partialSum (M : X → ℕ → Y) (g : ℕ → Y → Y → ℝ) (s : ℕ) (z : X) :=
  ∑ i ∈ range s, g i (M z i) (M z (i+1))

theorem prefix_known (hs : s ≤ t) : Known M t (partialSum M g s) := by
  intro z w he
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [he i (by omega),he (i+1) (by omega)]

theorem partial_succ (M : X → ℕ → Y) (g : ℕ → Y → Y → ℝ) (t : ℕ) (z : X) :
    partialSum M g (t+1) z = partialSum M g t z + g t (M z t) (M z (t+1)) :=
  sum_range_succ _ t

structure Centered (K : ℕ → Y → Chance Y) (g : ℕ → Y → Y → ℝ) (B : ℕ → ℝ) (T : ℕ) : Prop where
  mean : ∀ i, i < T → ∀ y, (K i y).E (g i y) = 0
  square : ∀ i, i < T → ∀ y, (K i y).E (fun w => g i y w ^ 2) ≤ B i

namespace Follows
variable (hf : Follows μ M K T) (hc : Centered K g B T)
include hf hc

theorem quadratic (ht : t < T) {f : X → ℝ} (h : Known M t f) :
    μ.E (fun z => f z * g t (M z t) (M z (t+1)) + g t (M z t) (M z (t+1)) ^ 2) ≤ B t := by
  rw [μ.add,hf.step ht h]
  simp only [hc.mean t ht,mul_zero,μ.const,zero_add]
  rw [hf t ht (fun z w => g t (M z t) w ^ 2) (by
    intro z w he;dsimp only;rw [he t le_rfl])]
  exact μ.upper fun z => hc.square t ht _

theorem control (V : ℕ → X → ℝ) (F : ℕ → X → ℝ)
    (h₀ : ∀ z, V 0 z ≤ 0)
    (ho : ∀ t, t < T → Known M t (F t))
    (hs : ∀ t, t < T → ∀ z, V (t+1) z ≤ V t z +
      (F t z * g t (M z t) (M z (t+1)) + g t (M z t) (M z (t+1)) ^ 2)) :
    μ.E (V T) ≤ ∑ i ∈ range T, B i := by
  suffices ∀ t, t ≤ T → μ.E (V t) ≤ ∑ i ∈ range t, B i from this T le_rfl
  intro t ht
  induction t with
  | zero => simpa using μ.upper h₀
  | succ t ih =>
    refine (μ.mono (hs t ht)).trans ?_
    rw [μ.add,sum_range_succ]
    exact add_le_add (ih (by omega)) (hf.quadratic hc ht (ho _ ht))

theorem variance :
    μ.E (fun z => partialSum M g T z ^ 2) ≤ ∑ i ∈ range T, B i := by
  refine hf.control hc (fun t z => partialSum M g t z ^ 2)
    (fun t z => 2*partialSum M g t z) (fun z => by simp [partialSum]) ?_ ?_
  · intro t _ z w he;dsimp only;rw [prefix_known le_rfl z w he]
  intro i _ z
  rw [partial_succ];exact le_of_eq (by ring)

omit hf hc in
def active (M : X → ℕ → Y) (g : ℕ → Y → Y → ℝ) (a : ℝ) (t : ℕ) (z : X) :=
  ∀ i, i ≤ t → |partialSum M g i z| < a

theorem maximal (ha : 0 < a) :
    μ.pr (fun z => ∃ t, t ≤ T ∧ a ≤ |partialSum M g t z|) ≤ (∑ i ∈ range T, B i) / a^2 := by
  let V (t : ℕ) (z : X) := if active M g a t z then partialSum M g t z ^ 2 else a^2
  let F (t : ℕ) (z : X) := if active M g a t z then 2*partialSum M g t z else 0
  refine le_trans (μ.markov (sq_pos_of_pos ha) (f := V T) ?_ ?_)
    (div_le_div_of_nonneg_right (hf.control hc V F ?_ ?_ ?_) (sq_nonneg _))
  · intro z;unfold V;split <;> positivity
  · rintro z ⟨t,ht,hh⟩
    exact le_of_eq (ite_eq_right_iff.mpr (fun he => ((he t ht).not_ge hh).elim)).symm
  · intro z
    have he : active M g a 0 z := by intro i hi;simp [Nat.eq_zero_of_le_zero hi,partialSum,ha]
    simp [V,he,partialSum]
  · intro t _ z w he
    have eq (i) (hi : i ≤ t) : partialSum M g i z = partialSum M g i w :=
      prefix_known hi z w he
    have hs : active M g a t z = active M g a t w := propext <|
      forall_congr' fun i => forall_congr' fun hi => by rw [eq i hi]
    dsimp only [F];rw [hs,eq t le_rfl]
  intro i _ z
  by_cases hi : active M g a i z
  · have upper : V (i+1) z ≤ partialSum M g (i+1) z ^ 2 := by
      unfold V
      split
      · exact le_rfl
      next hn =>
        unfold active at hn;push Not at hn
        obtain ⟨k,hk,hg⟩ := hn
        have hl : ¬k ≤ i := fun h => (hi k h).not_ge hg
        rw [show i+1 = k by omega]
        exact sq_le_sq.mpr ((abs_of_pos ha).trans_le hg)
    refine upper.trans_eq ?_
    rw [partial_succ];simp only [V,F,hi,ite_true];ring
  have hh : ¬active M g a (i+1) z := fun hw => hi fun k hk => hw k (by omega)
  simp [V,F,hh,hi,sq_nonneg]
end Follows

end Chance
end Competing
