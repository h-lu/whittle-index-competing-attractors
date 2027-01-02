module
public import Solutions.Attempt.Flank

/-! An intersection in the same block requires an off-phase exceptional coin row or a bad background. Distinct blocks factor exactly. -/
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

theorem pair (f : Fit B ε θ N K η) (hs : warm n ≤ s) (ht : s+W ≤ T) (hk : K ≤ N)
    (hd : d < ℓ) (hj : j < ℓ) (hne : d ≠ j) :
    (μ).pr (fun z => Noise.alarm A R₀ s (s+W) false K z ∧
        Noise.alarm A (Colony.residue n j) s (s+W) false K z) ≤
      W * (r₀ * ζ) + failure A η N T := by
  have hp := early hs
  have hh := joint (R := R₀) (init := false) (K := K) (b := s+W)
    h.legal f.size hp (S := Ico s (s+W)) (T := T)
    (fun u hu => (mem_Ico.mp hu).2.le.trans ht) (moderate f)
  rw [prob_window h hs ht hk,show (Ico s (s+W)).card = W by simp,ite_eq_right Bool.false_ne_true] at hh
  refine le_trans (Chance.cover _ ?_) (add_le_add hh (f.exceptional T))
  rintro z ⟨hd',hj'⟩
  refine or_iff_not_imp_right.mpr fun hg => ⟨hd',?_⟩
  obtain ⟨t,hl,hu,hr,hv⟩ := (f.law hs ht (not_not.mp hg) j false).necessary
    ((Island.alarm f.mass).mpr hj')
  refine ⟨t,mem_Ico.mpr ⟨hl,hu⟩,by omega,fun hv' => hne ((hv'.symm.trans hr).eq_of_lt_of_lt hd hj),?_⟩
  have hv' : 3*D/4 ≤ |Z A z t| := by
    simpa only [Island.sample,orient_abs,abs_neg] using hv.le.trans (le_abs_self _)
  linarith [f.built.valid.delta.1]

def any (P : Plan (2*n) (memory n)) (F : Finset ℕ) (a b K : ℕ)
    (z : Film (2*n) (memory n) N) :=
  ∃ d ∈ F, Noise.alarm P (Colony.residue n d) a b false K z

theorem block (f : Fit B ε θ N K η) (hs : warm n ≤ s) (ht : s+W ≤ T) (hk : K ≤ N)
    (hf : F ⊆ range ℓ) :
    F.card * (r₀ - F.card*(W * (r₀ * ζ) + failure A η N T)) ≤
    (μ).pr (any A F s (s+W) K) := by
  refine Chance.separated _ F (fun d => Noise.alarm A (Colony.residue n d) s (s+W) false K)
    (fun d _ => (prob_window h (init := false) hs ht hk).ge) ?_
    (fun _ hd _ hj => pair h f hs ht hk (mem_range.mp (hf hd)) (mem_range.mp (hf hj)))
    (fun _ d hd he => ⟨d,hd,he⟩)
  have hp : 0 ≤ r₀ := Chance.pos _ _
  have hv := (Chance.pos _ _).trans (f.exceptional T)
  unfold Noise.fade;positivity

theorem separate (hs : warm n ≤ s) (hu : s+W+warm n ≤ t) (ht : t+W ≤ T)
    (hk : K ≤ N) (F : Finset ℕ) :
    (μ).pr (fun z => any A F s (s+W) K z ∧ any A F t (t+W) K z) ≤
      F.card * (F.card * (r₀ * r₀)) := by
  let hit := fun d v => Noise.alarm (N := N) A (Colony.residue n d) v (v+W) false K
  refine Chance.all_le _ F (fun d z => ∃ j ∈ F, hit d s z ∧ hit j t z) ?_ ?_
  · rintro z ⟨⟨d,hd,hx⟩,j,hj,hy⟩
    exact ⟨d,hd,j,hj,hx,hy⟩
  intro d _
  refine Chance.all_le _ F (fun j z => hit d s z ∧ hit j t z) (fun _ => id) ?_
  intro j _
  unfold hit
  have hp := early (n := n) le_rfl
  rw [independent h.legal (by omega) ht,prob_window h hs (by omega) hk,prob_window h (by omega) ht hk]
  exact le_rfl

end Attempt
end Competing
