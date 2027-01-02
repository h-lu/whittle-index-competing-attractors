module
public import Solutions.Strike.Blocks

/-! Stopping at the first successful prescribed block. Conditioning on the observed past keeps the subsequent error cost independent of the number of trials. -/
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

local notation "runs" => streak (m := m) (p := p) b
local notation "ball" => hits (m := m) (p := p) b
local notation "calms" => calm (m := m) (p := p) b

namespace Trials
local notation "ready" => block (m := m) (p := p) b
local notation "empty₀" => missed (m := m) (p := p) b
local notation "good" => success (m := m) (p := p) b

local notation "past₀" => fun n z => empty₀ ((X₀) z) a L D B n
local notation "current₀" => fun n z => ready ((X₀) z) a L D B n
local notation "win" => fun n z => good ((X₀) z) a L D B n k
local notation "first₀" => fun n z => (past₀) n z ∧ (current₀) n z
local notation "rate₀" => (floor c D)^(2002*L)
local notation "cost₀" => (L:ℝ)*(2*M₀ / B^2)


theorem known_first : Known X (base a (n+1)*L) ((first₀) n) := by
  intro z w he
  exact congrArg₂ And (known_miss.later (Nat.mul_le_mul_right _ (base_mono a (Nat.le_succ n))) z w he)
    (known_block z w he)

theorem split_miss :
    μ.pr ((past₀) n) = μ.pr ((past₀) (n+1)) + μ.pr ((first₀) n) := by
  have hh z : (past₀) (n+1) z ↔ (past₀) n z ∧ ¬(current₀) n z := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩
    rintro ⟨h,h'⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs|rfl
    · exact h i hs
    exact h'
  rw [pr,pr,pr,← μ.add]
  apply μ.congr
  intro z
  rw [hh]
  dsimp only
  rw [meet,meet,reverse]
  ring

theorem all_missed (hx : Law h b μ T X) (ht : base a n*L ≤ T)
    (hc : Margin h c) (hp : 0 < c) (hD : 0 < D) (hs : D / √b.N ≤ c)
    (hb : 0 < B) (hl : 2*M₀ ≤ B^2) :
    μ.pr ((past₀) n) ≤ (1-rate₀)^n := by
  induction n with
  | zero => rw [pow_zero];exact μ.le _
  | succ n ih =>
    have h₁ := split_miss (μ := μ) (X := X) (P := P) (B := B) (D := D)
      (n := n) (a := a) (L := L)
    rw [← base_add] at ht
    have h₂ : μ.pr ((past₀) n) * rate₀ ≤ μ.pr ((first₀) n) :=
      hx.repeat_hit ht known_miss hc hp (shift_bound hD a n L) hs hb.le hl
    have h₃ := pow_le_one₀ (floor_pos c D).le (floor_le hp D) (n := 2002*L)
    rw [pow_succ]
    exact le_trans (by linarith only [h₁,h₂])
      (mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr h₃))

def lateLoss (b : Budget) (e : ℕ → V (size m p)) (a L : ℕ) (D B : ℝ) (n k : ℕ) :=
  (¬missed (m := m) (p := p) b e a L D B n) ∧ ¬success (m := m) (p := p) b e a L D B n k

local notation "lost" => fun n z => lateLoss (m := m) (p := p) b ((X₀) z) a L D B n k

theorem followup (hx : Law h b μ T X) (hk : k*L ≤ T) (ht : base a n ≤ k)
    (hb : 0 < B) :
    μ.pr ((lost) n) ≤ (1-μ.pr ((past₀) n))*cost₀ := by
  induction n with
  | zero =>
    rw [μ.never _ (fun z hz => hz.1 (fun i hi => by omega))]
    exact mul_nonneg (sub_nonneg.mpr (μ.le _)) (by positivity)
  | succ n ih =>
    have hh : base a (n+1)*L + (k-base a (n+1))*L ≤ T := by
      rw [← add_mul,Nat.add_sub_of_le ht];exact hk
    have he := hx.quiet hh
      (known_first (P := P) (X := X) (a := a) (n := n) (L := L) (D := D) (B := B)) hb
    have hf := ih ((base_mono a (Nat.le_succ n)).trans ht)
    refine le_trans (μ.cover ?_) ((add_le_add hf he).trans ?_)
    · intro z hz
      by_cases hp : (past₀) n z
      · right
        have hq : (current₀) n z := by
          by_contra hq
          apply hz.1
          intro i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs|rfl
          · exact hp i hs
          exact hq
        exact ⟨⟨hp,hq⟩,fun hc => hz.2 ⟨n,by omega,hq,hc⟩⟩
      left
      refine ⟨hp,?_⟩
      rintro ⟨i,hi,hi'⟩
      exact hz.2 ⟨i,by omega,hi'⟩
    rw [split_miss (n := n)]
    linarith

theorem failure (hx : Law h b μ T X) (hk : k*L ≤ T) (ht : base a n ≤ k)
    (hc : Margin h c) (hp : 0 < c) (hD : 0 < D) (hs : D / √b.N ≤ c)
    (hb : 0 < B) (hl : 2*M₀ ≤ B^2) :
    μ.pr (fun z => ¬(win) n z) ≤ (1-rate₀)^n + cost₀ := by
  have he := all_missed hx ((Nat.mul_le_mul_right _ ht).trans hk) hc hp hD hs hb hl
  have hf := followup (D := D) hx hk ht hb
  refine (μ.cover (q := (past₀) n) (r := (lost) n) ?_).trans
    (add_le_add he (hf.trans (mul_le_of_le_one_left (by positivity)
      (sub_le_self _ (μ.pos _)))))
  exact fun z hz => or_iff_not_imp_left.mpr (fun hh => ⟨hh,hz⟩)

theorem radius (m p L : ℕ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ 2*(size m p:ℝ) ≤ B^2 ∧ (L:ℝ)*(2*(size m p:ℝ)/B^2) ≤ ε/2 := by
  let y := (L:ℝ)*(2*(size m p:ℝ))/(ε/2)
  let R := 1 + 2*(size m p:ℝ) + y
  have hy : 0 ≤ y := by unfold y;positivity
  have hh : 1 ≤ R := by unfold R;linarith [Nat.cast_nonneg (α := ℝ) (size m p)]
  have h₁ := le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0)
  refine ⟨R,hh,le_trans ?_ h₁,?_⟩
  · unfold R;linarith
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hh) _),
    ← div_le_iff₀' (by positivity)]
  exact le_trans (by unfold R;linarith [Nat.cast_nonneg (α := ℝ) (size m p)] : y ≤ R) h₁

theorem tries (L : ℕ) (hp : 0 < c) (D) (hε : 0 < ε) :
    ∃ n : ℕ, (1-(floor c D)^(2002*L))^n ≤ ε/2 := by
  have hh := pow_le_one₀ (floor_pos c D).le (floor_le hp D) (n := 2002*L)
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hh)
    (sub_lt_self _ (pow_pos (floor_pos ..) _))).eventually
      (ge_mem_nhds (by positivity : 0 < ε/2))).exists

end Trials

end Innovation
end Competing
