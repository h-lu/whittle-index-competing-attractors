module
public import Solutions.Balance.Offset

/-! Decompose the terminal event into first detections and untouched returns. Keep the signed change in probability so that the errors are quadratic in the trial scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
namespace Balance
open Chance
variable {n : ℕ} {C : Construction n} {u d : Bool}
  {L p q x s e v a z R r : ℝ}


variable {Ω X : Type} {μ : Chance Ω} {E : Ω → Prop} {τ : Ω → ℕ}
  {G : Bool → X → Prop} {Z : Ω → ℕ → X} {t l : ℕ}
  {B A k h δ : ℝ}

def afterProb (p : ℝ) (u d : Bool) :=
  if d then (if u then (1:ℝ) else 0) else (if u then 1-p else p)

def trials (L : ℝ) (d : Bool) := if d then (1:ℝ) else L

def feeCount (L B : ℝ) := 8*L^2+4*L+2+B

theorem split (hh : 0 < μ.pr E) (u d : Bool)
    (hb : μ.pr (fun z => ¬ E z ∧ ¬ G d (Z z t)) ≤ B) :
    ind (d ≠ u) * (1-μ.pr E) - B +
      μ.pr E * (given hh).pr (fun z => G (!u) (Z z (τ z+l))) ≤
      μ.pr (fun z => G (!u) (Z z (endAt E τ t l z))) := by
  rw [given_pr,mul_div_cancel₀ _ hh.ne',← μ.compl]
  refine le_trans (add_le_add (sub_le_sub le_rfl hb) le_rfl) ?_
  simp only [pr,← Chance.mul,← Chance.sub,← Chance.add]
  apply μ.mono
  intro z
  by_cases hz : E z
  · simp [hz,endAt]
  by_cases hd : d = u
  · simp [hz,endAt,hd]
    exact le_trans (neg_nonpos.mpr (ind₀ _)) (ind₀ _)
  have he : (!u) = d := by cases u <;> cases d <;> simp_all
  by_cases hy : G d (Z z t) <;> simp [hz,endAt,hd,he,hy]

theorem slope_eq (u d : Bool) (L p : ℝ) :
    trials L d * (afterProb p u d - ind (d ≠ u)) = slope L p u d := by
  cases u <;> cases d <;> norm_num [trials,afterProb,ind,slope,sign]

theorem count_bound (hL : 1 ≤ L) (d : Bool) : trials L d ∈ Set.Icc 0 L := by
  cases d
  · exact ⟨zero_le_one.trans hL,le_rfl⟩
  exact ⟨zero_le_one,hL⟩

theorem count_error (hk : k ∈ Set.Icc (0:ℝ) L) (_hx : 0 ≤ x)
    (hb : k*x-8*k^2*x^2 ≤ h) (ht : h ≤ k*(x+4*x^2)+2*x^2) :
    |h-k*x| ≤ (8*L^2+4*L+2)*x^2 := by
  have hp := hk.1.trans hk.2
  have hs : k^2 ≤ L^2 := pow_le_pow_left₀ hk.1 hk.2 _
  have h1 := mul_le_mul_of_nonneg_right hs (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hk.2 (sq_nonneg x)
  have h3 := mul_nonneg hp (sq_nonneg x)
  have h4 := mul_nonneg (sq_nonneg L) (sq_nonneg x)
  exact abs_le.mpr (by constructor <;> linarith only [hb,ht,h1,h2,sq_nonneg x,h3,h4])

theorem lower (hL : 1 ≤ L) (hx : 0 ≤ x) (hd : 0 ≤ δ)
    (he : feeCount L B*x + L*δ ≤ e) (hr : q ∈ Set.Icc (0:ℝ) 1)
    (ha : afterProb p u d - δ ≤ q)
    (hb : trials L d*x-8*(trials L d)^2*x^2 ≤ h)
    (ht : h ≤ trials L d*(x+4*x^2)+2*x^2) :
    floorPr L p x e u d ≤ ind (d ≠ u)*(1-h) - B*x^2 + h*q := by
  have hk := count_bound hL d
  have hh := count_error hk hx hb ht
  have h1 : |q - ind (d ≠ u)| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [hr.1,hr.2,ind₀ (d ≠ u),ind₁ (d ≠ u)])
  have h2 := mul_le_of_le_one_right (abs_nonneg (h-trials L d*x)) h1
  rw [← abs_mul] at h2
  have h3 := (abs_le.mp (h2.trans hh)).1
  have h4 := mul_le_mul_of_nonneg_left ha (mul_nonneg hk.1 hx)
  have h5 := mul_le_mul_of_nonneg_right hk.2 (mul_nonneg hx hd)
  unfold feeCount at he
  rw [floorPr,← slope_eq]
  linarith only [h3,h4,h5,mul_le_mul_of_nonneg_right he hx]

theorem floor_on_film (hL : 1 ≤ L) (hx : 0 ≤ x) (hd : 0 ≤ δ)
    (he : feeCount L B*x + L*δ ≤ e)
    (hh : 0 < μ.pr E)
    (ha : afterProb p u d - δ ≤ (given hh).pr (fun z => G (!u) (Z z (τ z+l))))
    (hb : trials L d*x-8*(trials L d)^2*x^2 ≤ μ.pr E)
    (ht : μ.pr E ≤ trials L d*(x+4*x^2)+2*x^2)
    (hf : μ.pr (fun z => ¬ E z ∧ ¬ G d (Z z t)) ≤ B*x^2) :
    floorPr L p x e u d ≤ μ.pr (fun z => G (!u) (Z z (endAt E τ t l z))) :=
  (lower hL hx hd he ⟨Chance.pos _ _,Chance.le _ _⟩ ha hb ht).trans (split hh u d hf)

theorem allowance (hL : 0 < L) (he : 0 < e) :
    0 < e/2/L ∧ ∀ r : ℝ, 0 ≤ r → feeCount L B*x ≤ e/2*r →
      feeCount L B*x + L*(e/2/L*r) ≤ e*r := by
  refine ⟨by positivity,fun r _ h => ?_⟩
  rw [← mul_assoc,mul_div_cancel₀ _ hL.ne']
  linarith

end Balance
end Competing
