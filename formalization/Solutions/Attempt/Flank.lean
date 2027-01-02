module
public import Solutions.Attempt.Slide

/-! Bound the noise on every other residue near a random first exit. Impose no restrictions on the future noise of the winning residue. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background Noise
namespace Attempt
variable {m p N K t u : ℕ} {P : Plan m p}

variable {a b s j l d : ℕ} {init : Bool} {R Q : ℕ → Prop} {x : Row m p N} {z w : Film m p N}

open Calendar Island
variable {n T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {κ η r : ℝ}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "W" => raw n D ε N
local notation "R₀" => Colony.residue n d

variable {e : Film (2*n) (memory n) N}
local notation "X" => probe A d a init K e
local notation "Y" => probe A d b init K e
local notation "π₁" => policy (m := 2*n) (p := memory n) (N := N) R₀ a init K
local notation "π₂" => policy (m := 2*n) (p := memory n) (N := N) R₀ b init K

variable {H g k : ℕ} {F : Finset ℕ}
open Scale
variable (h : Scene B ε θ κ η r)
local notation "μ" => reel h.legal N T
local notation "ρ" => h.prob N (ite (init = true) (N-K) K)
local notation "ℓ" => period n
local notation "G" => Scale.guard D ε N
local notation "ζ" => (2*fade A ((D/100)^2/4) N)

theorem moderate (f : Fit B ε θ N K η) : D/100*(A).ε ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (by linarith [f.built.valid.delta.1]) (Rat.cast_nonneg.mpr f.legal.eps.le),
   by linarith [f.tiny (v := D/100) (by linarith [f.built.valid.delta.1])]⟩

def flank (P : Plan (2*n) (memory n)) (d t l : ℕ) (δ : ℝ) (z : Film (2*n) (memory n) N) :=
  ∀ u, t ≤ u+l → u < t+l → ¬Colony.residue n d u → |Z P z u| < δ/100

def sheltered (P : Plan (2*n) (memory n)) (a H l K : ℕ) (δ : ℝ) (z : Film (2*n) (memory n) N) :=
  ∀ d, d < period n → ∀ t, t < a+H → first P d a false K t z →
    a+l ≤ t ∧ flank P d t l δ z

theorem single (f : Fit B ε θ N K η) (ha : warm n ≤ a) (hd : d < ℓ)
    (hl : a+W ≤ t) (ht : t+W ≤ T) (hg : G < W) (hk : K ≤ N) :
    (μ).pr (fun z => resets A a T G K z ∧ first A d a init K t z ∧ ¬flank A d t W D z) ≤
      2*(W:ℝ) * (ρ * ζ) := by
  let b := t-G
  have hp := early ha
  have hb : a ≤ b := by unfold b;omega
  have hc : b+W ≤ T := by unfold b;omega
  have hh := joint (R := R₀) (init := init) (K := K) (b := b+W)
    h.legal f.size (hp.trans hb) (S := Ico (t-W) (t+W)) (T := T)
    (fun u hu => (mem_Ico.mp hu).2.le.trans ht) (moderate f)
  rw [prob_window h (ha.trans hb) hc hk,Nat.card_Ico,show t+W-(t-W)=2*W by omega,
    Nat.cast_mul,Nat.cast_ofNat] at hh
  refine le_trans (Chance.incl _ ?_) hh
  rintro z ⟨hz,he,hv⟩
  refine ⟨restart f ha hd hz he (by omega) hb (by unfold b;omega) (by unfold b;omega),?_⟩
  unfold flank at hv
  push Not at hv
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := hv
  exact ⟨u,mem_Ico.mpr ⟨by omega,h₂⟩,by omega,h₃,h₄⟩

theorem flanks (f : Fit B ε θ N K η) (ha : warm n ≤ a)
    (ht : a+H+W ≤ T) (hg : G < W) (hk : K ≤ N) :
    (μ).pr (fun z => resets A a T G K z ∧ ¬sheltered A a H W K D z) ≤
      ℓ * (h.prob N K + H*(2*(W:ℝ) * (h.prob N K * ζ))) := by
  let late := fun (d t : ℕ) z => resets (N := N) A a T G K z ∧
    a+W ≤ t ∧ first A d a false K t z ∧ ¬flank A d t W D z
  let risk := fun d z => Noise.alarm A (Colony.residue n d) a (a+W) false K z ∨
    ∃ t ∈ Ico a (a+H), late d t z
  conv_rhs => rw [← card_range ℓ]
  refine Chance.all_le _ _ risk ?_ ?_
  · rintro z ⟨hz,hv⟩
    unfold sheltered at hv
    push Not at hv
    obtain ⟨d,hd,t,hu,he,hx⟩ := hv
    refine ⟨d,mem_range.mpr hd,?_⟩
    rcases lt_or_ge t (a+W) with hl|hl
    · exact Or.inl ⟨t,he.1,hl,he.2.1,he.2.2.1⟩
    exact Or.inr ⟨t,mem_Ico.mpr ⟨he.1,hu⟩,hz,hl,he,hx hl⟩
  intro d hd
  refine le_trans (Chance.either _ _ _) (add_le_add ?_ ?_)
  · exact (prob_window h (init := false) ha (by omega) hk).le
  conv_rhs => rw [← show (Ico a (a+H)).card = H by simp]
  refine Chance.all_le _ _ (late d) (fun _ => id) ?_
  intro t hu
  by_cases hl : a+W ≤ t
  · have := mem_Ico.mp hu
    exact (Chance.incl _ (fun _ h' => ⟨h'.1,h'.2.2⟩)).trans
      (single h (init := false) f ha (mem_range.mp hd) hl (by omega) hg hk)
  rw [Chance.never _ _ (fun _ hv => hl hv.2.1)]
  have hp : 0 ≤ h.prob N K := Chance.pos _ _
  unfold Noise.fade;positivity

end Attempt
end Competing
