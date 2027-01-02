module
public import Solutions.Attempt.Pair

/-! Finite upper and lower bounds for continuous zero starts on an arbitrary subset of the residues. -/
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

local notation "r₀" => h.prob N K

theorem pack (f : Fit B ε θ N K η) (ha : warm n ≤ a) (ht : a+k*(W+warm n) ≤ T)
    (hk : K ≤ N) (hf : F ⊆ range ℓ) :
    k * (F.card * (r₀ - F.card*(W * (r₀ * ζ) + failure A η N T)) -
         k * (F.card * (F.card * (r₀ * r₀)))) ≤
    (μ).pr (any A F a (a+k*(W+warm n)) K) := by
  let start := fun j => a+j*(W+warm n)
  let hit := fun j => any (N := N) A F (start j) (start j + W) K
  have hb (j) : a ≤ start j := Nat.le_add_right ..
  have hs (i j) (hi : i < j) : start i + W + warm n ≤ start j := by
    have hh := Nat.mul_le_mul_right (W+warm n) hi
    rw [Nat.succ_mul] at hh
    unfold start;omega
  have hu (j) (hj : j ∈ range k) : start j + W ≤ start k := by
    have := hs j k (mem_range.mp hj);omega
  change start k ≤ T at ht
  have hv (i j) (hij : i < j) (hj : j ∈ range k) :
      (μ).pr (fun z => hit i z ∧ hit j z) ≤ F.card * (F.card * (r₀ * r₀)) :=
    separate h (ha.trans (hb i)) (hs i j hij) ((hu _ hj).trans ht) hk F
  conv_lhs => rw [← card_range k]
  refine Chance.separated _ _ hit
    (fun i hi => block h f (ha.trans (hb i)) ((hu i hi).trans ht) hk hf) ?_ ?_ ?_
  · have hp : 0 ≤ r₀ := Chance.pos _ _
    positivity
  · intro i hi j hj hne
    rcases hne.lt_or_gt with hl|hl
    · exact hv i j hl hj
    rw [Chance.iff _ (fun z => and_comm)]
    exact hv j i hl hi
  rintro z i hi ⟨d,hd,he⟩
  exact ⟨d,hd,include_test (isolated f.built d) (early ha) (hb _) (hu _ hi) he⟩

theorem ceiling (f : Fit B ε θ N K η) (ha : warm n ≤ a)
    (ht : a+H+W ≤ T) (hg : G < W) (hk : K ≤ N) (hf : F ⊆ range ℓ) :
    (μ).pr (fun z => resets A a T G K z ∧ any A F a (a+H) K z) ≤
      F.card * (r₀ + H * r₀ / ((W:ℝ)-G)) := by
  refine Chance.all_le _ F (fun d z => resets A a T G K z ∧
    Noise.alarm A (Colony.residue n d) a (a+H) false K z) ?_ ?_
  · rintro z ⟨hz,d,hd,he⟩
    exact ⟨d,hd,hz,he⟩
  exact fun d hd => slide h (init := false) f ha (mem_range.mp (hf hd)) ht hg hk

end Attempt
end Competing
