module
public import Solutions.Attempt.Phase
public import Solutions.Island.Strict

/-! Disjoint tests use disjoint data. The chance of an off-residue reservoir exception factors even during a test. -/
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

theorem independent (h : P.Admissible) {i : Bool} {T L : ℕ}
    (hs : s+l+(p+2) ≤ t) (ht : t+l ≤ T) :
    (reel h N T).pr (fun z => alarm P R s (s+l) init K z ∧ alarm P Q t (t+l) i L z) =
    (reel h N T).pr (alarm P R s (s+l) init K) * (reel h N T).pr (alarm P Q t (t+l) i L) := by
  have hv : Chance.Uses (Ico (t-(p+2)) (t+l)) (alarm (N := N) P Q t (t+l) i L) := by
    have hu := local_test (N := N) (P := P) (R := Q) (init := i) (K := L)
      (s := t-(p+2)) (b := p+2+l) (le_refl (p+2))
    rwa [← add_assoc, Nat.sub_add_cancel (show p+2 ≤ t by omega)] at hu
  exact Chance.independent _ _ (s := range (s+l)) (t := Ico (t-(p+2)) (t+l))
    (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le ht))
    (disjoint_left.mpr fun i hi hj => by have := mem_range.mp hi;have := (mem_Ico.mp hj).1;omega)
    timed.uses hv

def outside (P : Plan m p) (R : ℕ → Prop) (S : Finset ℕ) (c : ℝ) (z : Film m p N) :=
  ∃ t ∈ S, 0 < t ∧ ¬R t ∧ c ≤ |Z P z t|

theorem joint (h : P.Admissible) {T : ℕ} {S : Finset ℕ} {c : ℝ}
    (hn : 0 < N) (ha : p+2 ≤ a) (ht : ∀ t ∈ S, t ≤ T) (hc : c*P.ε ∈ Set.Icc (0:ℝ) 1) :
    (reel h N T).pr (fun z => alarm P R a b init K z ∧ outside P R S c z) ≤
      S.card * ((reel h N T).pr (alarm P R a b init K) * (2*fade P (c^2/4) N)) := by
  let F := alarm (N := N) P R a b init K
  refine Chance.all_le _ S (fun t z => F z ∧ 0 < t ∧ ¬ R t ∧ c ≤ |Z P z t|) ?_ ?_
  · rintro z ⟨hf,t,ht',hx⟩
    exact ⟨t,ht',hf,hx⟩
  intro t hu
  by_cases hv : 0 < t ∧ ¬R t
  · cases t with
    | zero => exact (lt_irrefl _ hv.1).elim
    | succ t =>
      refine le_trans (Chance.incl _ (q := fun z => F z ∧ c ≤ |Z P z (t+1)|)
        fun _ h' => ⟨h'.1,h'.2.2.2⟩) ?_
      rw [Noise.factor h (t := t) (ht _ hu) (F := F) (skips_alarm ha (Or.inl hv.2))
        (fun x => c ≤ |x|)]
      exact mul_le_mul_of_nonneg_left (Noise.upper h hn hc) (Chance.pos _ _)
  rw [Chance.never _ _ (fun _ h' => hv ⟨h'.2.1,h'.2.2.1⟩)]
  exact mul_nonneg (Chance.pos _ _) (by unfold fade; positivity)

open Calendar Island
variable {n T : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {κ η r : ℝ}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "W" => raw n D ε N
local notation "R₀" => Colony.residue n d

theorem prob_window (h : Scene B ε θ κ η r) (hs : warm n ≤ s) (ht : s+W ≤ T) (hk : K ≤ N) :
    (reel h.legal N T).pr (alarm A R₀ s (s+W) init K) = h.prob N (if init then N-K else K) := by
  have hw : warm n ≡ 0 [MOD period n] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  rw [prob_shift h.legal (early le_rfl) hw hs (show period n ∣ W from dvd_mul_right _ _) ht]
  cases init
  · rfl
  exact h.down N K hk

end Attempt
end Competing
