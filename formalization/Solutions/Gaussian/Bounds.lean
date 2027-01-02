module
public import Solutions.Gaussian.Direction
public import Solutions.Calibration.Period

/-! A uniform Lipschitz bound for a projected conditional covariance. No special position within a clipping cell is assumed. -/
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


open Calibration
open scoped RealInnerProductSpace
variable {G : Screen m} {w : ℕ → ℝ} {d : V 2}

open Support
variable {L : ℕ} {B : ℝ}

def fees (G : Screen m) (P : Plan m p) (d : V 2) (t : ℕ)
    (j : State (size m p)) (r : Bool) :=
  quad d.ofLp (fun a c => G.value P.device a c (t+1) j r)

structure Limit (G : Screen m) (P : Plan m p) (d : V 2) (B : ℝ) : Prop where
  pos : 0 < B
  scalar : ∀ i j, |Innovation.scalar G P d i j| ≤ B
  lip : ∀ i, costBound (fees G P d i) ≤ B

theorem uniform (hr : G.Repeats P.device L) (hl : 0 < L) (d : V 2) :
    ∃ B, Limit G P d B := by
  let f := fun z : Fin L × Node m p =>
    |scalar G P d z.1.val z.2| + costBound (fees G P d z.1.val)
  obtain ⟨v,_,hv⟩ := exists_max_image univ f ⟨(⟨0,hl⟩,spare),mem_univ _⟩
  have he (i j) : |scalar G P d i j| + costBound (fees G P d i) ≤ f v := by
    let r := i % L
    have ha : i+1 ≡ r+1 [MOD L] := (Nat.mod_modEq _ _).symm.add_right 1
    have hs (a) := hr a ha
    have hu : scalar G P d i j = scalar G P d r j := by
      unfold scalar;congr 1;funext a;unfold view;rw [hs]
    have hw : fees G P d i = fees G P d r := by
      funext k b
      unfold fees;congr 1;funext a c;unfold Screen.value Screen.cov;rw [hs,hs]
    rw [hu,hw]
    exact hv (⟨r,Nat.mod_lt _ hl⟩,j) (mem_univ _)
  have hp : 0 ≤ f v := add_nonneg (abs_nonneg _) (costBound_nonneg _)
  refine ⟨f v + 1,by positivity,?_,?_⟩
  · intro i j;linarith [he i j,costBound_nonneg (fees G P d i)]
  intro i;linarith [he i spare,abs_nonneg (scalar G P d i spare)]

theorem Limit.compare (hb : Limit G P d B) (q t) (x y : V (size m p)) :
    |moment G P d q t x - moment G P d q t y| ≤ B * ‖x-y‖ := by
  have he := weighted_diff (fees G P d t) q q x y
  rw [Real.norm_eq_abs,sub_self,abs_zero,zero_add] at he
  rw [moment,moment,G.quad_noise,G.quad_noise]
  exact he.trans (mul_le_mul_of_nonneg_right (hb.lip _) (norm_nonneg _))

theorem Limit.bound (hb : Limit G P d B) (q t) {x : V (size m p)} (hx : Competing.simplex x) :
    |moment G P d q t x| ≤ B := by
  have hz : moment G P d q t 0 = 0 := by
    rw [moment,G.quad_noise]
    simp [z,Arm.allocation]
  have hv := hb.compare q t x 0
  rw [hz,sub_zero,sub_zero] at hv
  exact hv.trans (mul_le_of_le_one_right hb.pos.le hx.norm_le)

end Innovation
end Competing
