module
public import Solutions.Gaussian.Normal

/-! From uniform tracking outside a short initial transient to replacement of the conditional covariances. -/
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


open Calibration Real Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {G : Screen m} {L : ℕ} {e B : ℝ} {S : Mat 2}

namespace Trial

def follows (R : Trial m p) (L a : ℕ) (δ : ℝ) (z : R.Ω) : Prop :=
  ∀ i, a ≤ i → i < R.n*L → ‖point R.b (R.X z i) - R.Y i‖ ≤ δ

def Tracks (A : ℕ → Trial m p) (L : ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℕ, ∀ᶠ k in atTop, (A k).μ.pr
    (fun z => ¬(A k).follows L a δ z) ≤ δ

variable {A : ℕ → Trial m p} {R : Trial m p} {δ : ℝ} {a : ℕ}

theorem price (hy : ∀ i, Competing.simplex (R.Y i)) (hn : 0 < R.n)
    (hδ : 0 < δ) (ht : R.μ.pr (fun z => ¬R.follows L a δ z) ≤ δ) :
    R.average L ≤ 2*a/R.n + 3*L*δ := by
  have hu (z : R.Ω) (i) : ‖point R.b (R.X z i) - R.Y i‖ ≤ 2 :=
    (norm_sub_le ..).trans ((add_le_add (Empirical.simplex _).norm_le (hy i).norm_le).trans
      (by norm_num))
  have hi (i) (hh : i ∈ range (R.n*L)) :
      R.distance i ≤ (if i < a then 2 else 0) + 3*δ := by
    by_cases hl : i < a
    · rw [ite_eq_left hl]
      exact (R.μ.upper (fun z => hu z i)).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hl,zero_add]
    refine le_trans (b := δ + 2*R.μ.pr (fun z => ¬R.follows L a δ z)) ?_ (by linarith)
    rw [Chance.pr,← Chance.mul,← R.μ.const δ,← R.μ.add]
    refine R.μ.mono fun z => ?_
    by_cases he : R.follows L a δ z
    · simp only [show R.μ.E (fun _ => δ) = δ from R.μ.const δ,he,not_true_eq_false,
        Chance.no,not_false_eq_true,mul_zero,add_zero]
      exact he i (le_of_not_gt hl) (mem_range.mp hh)
    simp only [R.μ.const,he,not_false_eq_true,Chance.yes,mul_one]
    linarith [hu z i]
  have hv := sum_le_sum hi
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range] at hv
  have hl : ((range (R.n*L)).filter (· < a)).card ≤ a :=
    (card_le_card (show (range (R.n*L)).filter (· < a) ⊆ range a from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [average,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  push_cast at hv
  linarith [Nat.cast_le (α := ℝ) |>.mpr hl]

theorem Tracks.average_zero (ht : Tracks A L) (hl : 0 < L)
    (hn : Tendsto (fun k => (A k).n) atTop atTop)
    (hy : ∀ᶠ k in atTop, ∀ i, Competing.simplex ((A k).Y i)) :
    Tendsto (fun k => (A k).average L) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/(6*L)
  obtain ⟨a,ha⟩ := ht δ (by unfold δ;positivity)
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn).const_div_atTop (2*(a:ℝ))
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hy,ha,
    hc.eventually (gt_mem_nhds (by exact half_pos he))] with k hk hx hv hh
  have hp : 0 ≤ (A k).average L := div_nonneg
    (sum_nonneg fun _ _ => (A k).μ.lower fun _ => norm_nonneg _) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  have hu : 3*L*δ = ε/2 := by unfold δ;field_simp;ring
  have hs := price hx hk (by unfold δ;positivity) hv
  change 2*(a:ℝ)/(A k).n < ε/2 at hh
  linarith
end Trial

end Innovation
end Competing
