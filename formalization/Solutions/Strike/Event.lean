module
public import Solutions.Innovation.Maximal
public import Solutions.Signal.Ball
public import Solutions.Timing.Grid

/-! One-step event law after an arbitrary observed prefix. Prescribed balls are measured in the scaled innovation coordinates. -/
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
variable {a s i j k l r n L H : ℕ} {c B D A ε : ℝ} {v : ℕ → ℝ} {d : Ω → Prop}
local notation "e₀" => error P b
local notation "X₀" => fun z => error P b (X z)
local notation "M₀" => (size m p:ℝ)
local notation "J" => jump m p


def hits (b : Budget) (v : V (size m p)) (a R : ℝ) :=
  ‖√b.N • v - a • jump m p‖ ≤ R

theorem unscale {x : V (size m p)} (h : hits (m := m) (p := p) b x A B) :
    Signal.Ball x (A*Timing.σ b.N) (B*Timing.σ b.N) := by
  have hp := b.N_real
  rw [Signal.Ball,Timing.σ]
  have he : x - (A*(√b.N)⁻¹) • J = (√b.N)⁻¹ • (√b.N • x - A • J) := by
    rw [smul_sub,inv_smul_smul₀ (by positivity),smul_smul,mul_comm]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Law.joint (hx : Law h b μ T X) (ht : t < T) (hd : Known X t d)
    (g : Row m p b.N → Row m p b.N → Prop) :
    μ.pr (fun z => d z ∧ g (X z t) (X z (t+1))) =
      μ.E (fun z => ind (d z) * (next h (X z t) (take b.K (X z t))).pr (g (X z t))) := by
  simp only [pr,meet]
  exact hx.follows.step ht (fun z w he => congrArg ind (hd z w he))
    (fun x y => ind (g x y))

def floor (c D : ℝ) := 1/4 * exp (-(2/c*D^2))

theorem floor_pos (c D) : 0 < floor c D := by unfold floor;positivity

theorem floor_le (hc : 0 < c) (D) : floor c D ≤ 1 := by
  have hh := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ 2/c*D^2))
  unfold floor;linarith

theorem Law.present (hx : Law h b μ T X) (ht : t < T) (hd : Known X t d)
    (hc : Margin h c) (hp : 0 < c) (ha : |A| ≤ D) (hs : D / √b.N ≤ c)
    (hb : 0 ≤ B) (hl : 2*M₀ ≤ B^2) :
    μ.pr d * floor c D ≤ μ.pr (fun z => d z ∧ hits (m := m) (p := p) b ((X₀) z (t+1)) A B) := by
  have he : |A / √b.N| ≤ c := by
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ √b.N)]
    exact (div_le_div_of_nonneg_right ha (by positivity)).trans hs
  change _ ≤ μ.pr (fun z => d z ∧ ‖shiftError P b A (X z t) (X z (t+1))‖ ≤ B)
  rw [hx.joint ht hd (fun x y => ‖shiftError P b A x y‖ ≤ B),pr,← μ.right]
  refine μ.mono fun z => mul_le_mul_of_nonneg_left
    (le_trans ?_ (prescribe hc he (X z t) hb hl)) (ind₀ _)
  unfold floor
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (ha.trans (le_abs_self _))) (by positivity)))) (by norm_num)

theorem Law.outside (hx : Law h b μ T X) (ht : t < T) (hd : Known X t d) (hb : 0 < B) :
    μ.pr (fun z => d z ∧ ¬hits (m := m) (p := p) b ((X₀) z (t+1)) 0 B) ≤
      μ.pr d * (M₀ / B^2) := by
  obtain ⟨c,hp,hc⟩ := room h
  have he : |0 / √b.N| ≤ c := by simpa using hp.le
  change μ.pr (fun z => d z ∧ ¬‖shiftError P b 0 (X z t) (X z (t+1))‖ ≤ B) ≤ _
  rw [hx.joint ht hd (fun x y => ¬‖shiftError P b 0 x y‖ ≤ B),pr,← μ.right]
  refine μ.mono fun z => mul_le_mul_of_nonneg_left ?_ (ind₀ _)
  rw [← stationary hc he]
  exact le_trans ((push hc he (X z t)).law.markov (by positivity : 0 < B^2)
    (fun y => sq_nonneg ‖shiftError P b 0 (X z t) y‖) (fun y hy =>
      pow_le_pow_left₀ hb.le (le_of_not_ge hy) _))
    (div_le_div_of_nonneg_right (spread hc he (X z t)) (sq_nonneg _))

theorem observed_error (ht : u ≤ t) :
    Known X t (fun z => (X₀) z u) := by
  intro z w he
  cases u with
  | zero => rfl
  | succ u =>
    simp only [error,he u (by omega),he _ ht]

def streak (b : Budget) (e : ℕ → V (size m p)) (a n : ℕ) (v : ℕ → ℝ) (B : ℝ) :=
  ∀ i, a ≤ i → i < a+n → hits (m := m) (p := p) b (e (i+1)) (v i) B

theorem observed_streak :
    Known X (a+n) (fun z => streak (m := m) (p := p) b ((X₀) z) a n v B) := by
  intro z w he
  apply propext
  have hh i (hi : i < a+n) := observed_error (X := X) (P := P) (show i+1 ≤ a+n from hi) z w he
  dsimp only at hh
  constructor <;> intro hf i hl hu <;> dsimp only
  · rw [← hh i hu];exact hf i hl hu
  rw [hh i hu];exact hf i hl hu

theorem Law.repeat_hit (hx : Law h b μ T X) (ht : a+n ≤ T) (hd : Known X a d)
    (hc : Margin h c) (hp : 0 < c) (ha : ∀ i, |v i| ≤ D) (hs : D / √b.N ≤ c)
    (hb : 0 ≤ B) (hl : 2*M₀ ≤ B^2) :
    μ.pr d * (floor c D)^n ≤ μ.pr (fun z =>
      d z ∧ streak (m := m) (p := p) b ((X₀) z) a n v B) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact μ.incl fun z hz => ⟨hz,fun i hi hu => by omega⟩
  | succ n ih =>
    have hh : Known X (a+n) (fun z =>
        d z ∧ streak (m := m) (p := p) b ((X₀) z) a n v B) := by
      intro z w he
      exact congrArg₂ And (hd.later (by omega : a ≤ a+n) z w he)
        (observed_streak (X := X) (P := P) (a := a) (n := n) (v := v) (B := B) z w he)
    rw [pow_succ,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (floor_pos ..).le)
      ((hx.present (by omega : a+n < T) hh hc hp (ha (a+n)) hs hb hl).trans (μ.incl ?_))
    rintro z ⟨⟨hz,hw⟩,hv⟩
    refine ⟨hz,fun i hi hu => ?_⟩
    rcases lt_or_eq_of_le (show i ≤ a+n by omega) with hi'|rfl
    · exact hw i hi hi'
    exact hv

end Innovation
end Competing
