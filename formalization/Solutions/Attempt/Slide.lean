module
public import Solutions.Attempt.First

/-! Explicit upper probabilities by averaging over every start, without conditioning on a good background. -/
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

def safe (P : Plan (2*n) (memory n)) (a T g K : ℕ) (η : ℝ)
    (z : Film (2*n) (memory n) N) := Good P η T z ∧ resets P a T g K z

theorem unsafe_prob (f : Fit B ε θ N K η) (hs : Sized A D κ η r N) (ha : warm n ≤ a) :
    (μ).pr (fun z => ¬safe A a T G K η z) ≤ failure A η N T +
      ℓ * (2 * ((↑(T+1) : ℝ) * E (-(20*waitRate κ ε)) N)) := by
  let bad := fun d i s z => a ≤ s ∧ s+G ≤ T ∧ stall (N := N) A η T K d a s (s+G) i z
  let any := fun d i z => ∃ s ∈ range (T+1), bad d i s z
  let one := fun d z => ∃ i ∈ (univ : Finset Bool), any d i z
  refine le_trans (Chance.cover _ (q := fun z => ¬Good A η T z)
    (r := fun z => ∃ d ∈ range ℓ, one d z) ?_) (add_le_add (f.exceptional T) ?_)
  · intro z hz
    by_cases hg : Good A η T z
    · right
      have hr : ¬resets A a T G K z := fun hv => hz ⟨hg,hv⟩
      unfold resets at hr;push Not at hr
      obtain ⟨d,hd,i,s,hl,hu,he,hv⟩ := hr
      exact ⟨d,mem_range.mpr hd,i,mem_univ _,s,mem_range.mpr (by omega),hl,hu,
        hg,fun hh => he ((Island.alarm f.mass).mp hh),hv⟩
    exact Or.inl hg
  conv_rhs => rw [← card_range ℓ]
  refine Chance.all_le _ _ one (fun _ => id) ?_
  intro d _
  rw [show (2:ℝ) = ↑(univ : Finset Bool).card by simp]
  refine Chance.all_le _ _ (any d) (fun _ => id) ?_
  intro i _
  conv_rhs => rw [← card_range (T+1)]
  refine Chance.all_le _ _ (bad d i) (fun _ => id) ?_
  intro s _
  by_cases hb : a ≤ s ∧ s+G ≤ T
  · exact (Chance.incl _ (fun _ h' => h'.2.2)).trans
      (f.memory_return hs ha hb.1 hb.2 le_rfl d i)
  rw [Chance.never _ _ (fun _ h' => hb ⟨h'.1,h'.2.1⟩)]
  exact (Scale.pos ..).le

theorem slide (f : Fit B ε θ N K η) (ha : warm n ≤ a) (hd : d < ℓ)
    (ht : a+H+W ≤ T) (hg : G < W) (hk : K ≤ N) :
    (μ).pr (fun z => resets A a T G K z ∧ Noise.alarm A R₀ a (a+H) init K z) ≤
      ρ + H * ρ / ((W:ℝ)-G) := by
  let q := fun b => Noise.alarm (N := N) A R₀ b (b+W) init K
  let p := fun z => resets (N := N) A a T G K z ∧
    ∃ t, a+W ≤ t ∧ t < a+H ∧ first A d a init K t z
  refine le_trans (Chance.cover _ (q := q a) (r := p) ?_) (add_le_add ?_ ?_)
  · rintro z ⟨hz,he⟩
    obtain ⟨t,ht',hh⟩ := has_first he
    rcases lt_or_ge t (a+W) with hl|hl
    · exact Or.inl ⟨t,hh.1,hl,hh.2.1,hh.2.2.1⟩
    exact Or.inr ⟨hz,t,hl,ht',hh⟩
  · exact (prob_window h ha (by omega) hk).le
  rw [le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hg)),mul_comm]
  have he : (Ico a (a+H)).card = H := by simp
  refine le_trans (Chance.weighted _ (Ico a (a+H)) q (a := ρ) ?_ ?_) (by rw [he])
  · intro b hb
    have := mem_Ico.mp hb
    exact (prob_window h (ha.trans this.1) (by omega) hk).le
  rintro z ⟨hz,t,hl,hu,hh⟩
  exact detects f ha hd hz hh (by omega) hg.le hl hu

end Attempt
end Competing
