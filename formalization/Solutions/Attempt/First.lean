module
public import Solutions.Attempt.Clear
public import Solutions.Chance.Count

/-! A first exit renews many overlapping tests, including for the full start. All pre-exit returns are imposed only when the trajectory has not crossed. -/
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

variable {H g : ℕ}

def first (P : Plan (2*n) (memory n)) (d a : ℕ) (i : Bool) (K t : ℕ)
    (z : Film (2*n) (memory n) N) :=
  a ≤ t ∧ Colony.residue n d t ∧ Noise.boundary i K (probe P d a i K z t) ∧
    ¬Noise.alarm P (Colony.residue n d) a t i K z

theorem has_first (he : Noise.alarm A R₀ a b init K e) :
    ∃ t, t < b ∧ first A d a init K t e := by
  refine ⟨Nat.find he,(Nat.find_spec he).2.1,(Nat.find_spec he).1,
    (Nat.find_spec he).2.2.1,(Nat.find_spec he).2.2.2,?_⟩
  rintro ⟨u,hu,hv,hr,hx⟩
  exact Nat.find_min he hv ⟨hu,hv.trans (Nat.find_spec he).2.1,hr,hx⟩

def resets (P : Plan (2*n) (memory n)) (a T g K : ℕ) (z : Film (2*n) (memory n) N) :=
  ∀ d, d < period n → ∀ i : Bool, ∀ s, a ≤ s → s+g ≤ T →
    ¬Noise.alarm P (Colony.residue n d) a (s+g) i K z →
    pause n d s (s+g) (Island.sample P d a i K z)

theorem restart (h : Fit B ε θ N K η) (ha : warm n ≤ a)
    (hd : d < period n) (hz : resets A a T g K e)
    (he : first A d a init K t e) (ht : t ≤ T)
    (hb : a ≤ b) (hu : b+g ≤ t) (hs : t < b+l) :
    Noise.alarm A R₀ b (b+l) init K e := by
  have hm := hz d hd init (t-g) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : g ≤ t)] at hm
  exact renewed h ha hb (by omega) (Nat.sub_le t g) he.2.1 (hm he.2.2.2) he.2.2.1 hs

theorem detects (h : Fit B ε θ N K η) (ha : warm n ≤ a)
    (hd : d < period n) (hz : resets A a T g K e)
    (he : first A d a init K t e) (ht : t ≤ T) (hg : g ≤ l)
    (hl : a+l ≤ t) (hu : t < a+H) :
    ∃ J ⊆ Ico a (a+H), (l:ℝ)-g ≤ (J.card:ℝ) ∧
      ∀ b ∈ J, Noise.alarm A R₀ b (b+l) init K e := by
  refine ⟨Ico (t+1-l) (t+1-g),fun u h' => mem_Ico.mpr ?_,?_,?_⟩
  · have := mem_Ico.mp h';omega
  · rw [Nat.card_Ico,show t+1-g-(t+1-l)=l-g by omega,Nat.cast_sub hg]
  intro b hb
  have := mem_Ico.mp hb
  exact restart h ha hd hz he ht (by omega) (by omega) (by omega)

end Attempt
end Competing
