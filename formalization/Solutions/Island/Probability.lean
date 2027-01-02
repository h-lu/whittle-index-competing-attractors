module
public import Solutions.Island.Fit
public import Solutions.Noise.Request

/-! Explicit finite-window probability bounds with one exceptional-background term. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {P : Plan (2*n) (memory n)} {T N K : ℕ} {i : Bool}
  {z w : Film (2*n) (memory n) N}
local notation "R" => Colony.residue n d

variable {B : Board n} {ε : ℚ} {θ : Trim n}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "qK" => Hardware.β (B.apparatus ε θ) ((K:ℝ)/N)

open Noise

def failure (P : Plan (2*n) (memory n)) (η : ℝ) (N T : ℕ) :=
  T * (loss (2*n) (memory n) N * errorBound P N η)

theorem signed_z {v : ℝ}
    (hv : |Z P z t - (-orient i v)| < r) :
    |(sample P d a i K z).z t - v| < r := by
  cases i
  · simp [sample,orient] at hv ⊢
    rw [abs_lt] at hv ⊢;constructor <;> linarith
  simpa [sample,orient] using hv

namespace Fit
variable (h : Fit B ε θ N K η)
include h

theorem exceptional (T : ℕ) :
    (reel h.legal N T).pr (fun z => ¬Good A η T z) ≤ failure A η N T :=
  fail h.legal h.built.valid.bound ⟨h.pos.le,by linarith [h.small,h.built.valid.delta.2]⟩ N T

theorem tiny {v : ℝ} (hv : v ≤ D) : v*(A).ε ≤ 1/8 := by
  have hu : (ε:ℝ) < 1/64 := by
    have hc : 0 < (1-64*ε:ℚ) := h.built.slow.survive
    have := Rat.cast_pos (K := ℝ) |>.mpr hc
    push_cast at this;linarith
  have he := Rat.cast_pos (K := ℝ) |>.mpr h.built.slow.pos
  change v*(ε:ℝ) ≤ _
  nlinarith [h.built.valid.delta.2]

theorem upper (ha : warm n ≤ a) (hb : a ≤ b) (ht : b ≤ T) (d : ℕ) (i : Bool) :
    (reel h.legal N T).pr (Noise.alarm A (Colony.residue n d) a b i K) ≤
      (↑(b-a) : ℝ)*(2*fade A ((3*D/4)^2/4) N) + failure A η N T := by
  have hs : 1 ≤ a := by have := early ha;omega
  have hd : 3*D/4*(A).ε ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by linarith [h.built.valid.delta.1]) (Rat.cast_nonneg.mpr h.legal.eps.le),
     by linarith [h.tiny (v := 3*D/4) (by linarith [h.built.valid.delta.1])]⟩
  refine le_trans (Chance.cover _ ?_) (add_le_add
    (outside h.legal h.size (s := a-1) (j := b-a) (by omega : a-1+(b-a) ≤ T) hd)
    (h.exceptional T))
  intro z hz
  apply or_iff_not_imp_right.mpr
  intro hg
  obtain ⟨t,htu,htb,_,hv⟩ := (h.law ha ht (not_not.mp hg) d i).necessary
    ((Island.alarm h.mass).mpr hz)
  refine ⟨t,by omega,by omega,?_⟩
  simpa only [sample,orient_abs,abs_neg] using hv.le.trans (le_abs_self _)

theorem lower (ha : warm n ≤ a) (hb : a+duration n D ≤ b) (ht : b ≤ T)
    (hl : 2*fade A (D^2/4) N ≤ 1/2) (d : ℕ) (i : Bool) :
    cost A N D (duration n D) ≤
      (reel h.legal N T).pr (Noise.alarm A (Colony.residue n d) a b i K) + failure A η N T := by
  have hs : a-1+1=a := by have := early ha;omega
  refine (obtain_request h.legal h.size (s := a-1) (j := duration n D)
    (by omega : a-1+duration n D ≤ T) h.built.valid.delta.1 (h.tiny le_rfl)
    (v := -orient i (4*D)) (by rw [abs_neg,orient_abs,abs_of_pos (by linarith [h.built.valid.delta.1])])
    hl).trans (le_trans (Chance.cover _ ?_) (add_le_add le_rfl (h.exceptional T)))
  intro z hz
  apply or_iff_not_imp_right.mpr
  intro hg
  apply (Island.alarm h.mass).mp
  apply (h.law ha ht (not_not.mp hg) d i).force hb
  intro t h₁ h₂ _
  have hv := signed_z (d := d) (a := a) (K := K) (hz.at_time (t := t) (by omega) (by omega))
  linarith [(abs_lt.mp hv).1]

end Fit

end Calendar.Island
end Competing
