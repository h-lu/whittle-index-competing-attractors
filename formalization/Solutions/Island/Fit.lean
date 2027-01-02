module
public import Solutions.Island.Sample

/-! Transfer the empirical estimate to both signed walks, including the current and delayed capacity errors. -/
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

theorem signed {c x z v w : ℝ} (hd : δ ∈ Set.Ioo (0:ℝ) (1/10000))
    (hc : |c-1| ≤ 2*η) (hw : i = true → |w+v-1| ≤ 2*η)
    (he : i = false → w = v)
    (h : |x - (δ-β-(1+2*δ)*v+z)| ≤ η) :
    |side i c (-x) - ((1+2*δ)*w-δ+orient i β+orient i (-z))| ≤ 8*η := by
  have hh := (abs_nonneg _).trans h
  cases i
  · rw [he rfl];simp only [side,orient,Bool.false_eq_true,↓reduceIte]
    rw [abs_le];constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  have hu := hw rfl
  have hl : |(1+2*δ)*(w+v-1)| ≤ 4*η := by
    rw [abs_mul,abs_of_pos (by linarith [hd.1] : 0 < 1+2*δ)]
    exact (mul_le_mul_of_nonneg_left hu (by linarith [hd.1])).trans
      (by nlinarith [hd.2])
  simp only [side,orient,↓reduceIte]
  rw [abs_le];constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

def warm (n : ℕ) := 2*span n

theorem early (ha : warm n ≤ a) : memory n + 2 ≤ a := by
  unfold warm at ha;rw [span_eq] at ha;omega

structure Fit (B : Board n) (ε : ℚ) (θ : Trim n) (N K : ℕ) (η : ℝ) : Prop where
  built : B.Built ε θ
  size : 0 < N
  quota : |(B.apparatus ε θ).β ((K:ℝ)/N)| ≤ (B.δ:ℝ)/20
  pos : 0 < η
  small : η ≤ (B.δ:ℝ)/1000

namespace Fit
variable (h : Fit B ε θ N K η)
include h

theorem legal : (A).Admissible := h.built.valid.fits.admissible h.built.slow h.built.trim
theorem mass : 0 < Background.mass A N := mass_pos h.legal h.size

theorem law (ha : warm n ≤ a) (hb : b ≤ T) (hz : Good A η T z) (d : ℕ) (i : Bool) :
    Law n d a b D (orient i qK) (8*η) (sample A d a i K z) := by
  have hs : span n ≤ a := by unfold warm at ha;omega
  let X := probe A d a i K z
  have hh (t) (ht : memory n+2 ≤ t) (hu : t < b) : |cap A (X t)-1| ≤ 2*η :=
    (hz.at_date ht (by omega) _ _).close h.legal h.size
  refine ⟨hs,h.built.valid.delta,by rw [orient_abs];exact h.quota,by linarith [h.small,h.pos],
    fun u _ hu hr => before hu hr,fun t ht hu _ => ?_,fun t ht _ hr => action h.mass ht hr,?_⟩
  · exact (hh t ((early ha).trans ht) hu).trans (by linarith [h.small,h.built.valid.delta.2])
  intro t ht hu hr
  have hm := hz.single h.built ((early ha).trans ht) (hu.le.trans hb)
    (show Colony.residue n d t from hr) h.size (fun _ => pool i) a i K
  have hp (u) (h' : Parent n t u) : |cap A (X u)-1| ≤ 2*η := by
    apply hh u _ (h'.lt.trans hu)
    have := h'.near;have := block_pos n
    unfold warm at ha
    have he := twice n
    have he' := span_eq n
    omega
  refine signed (β := qK) (v := mean n (served A (policy (Colony.residue n d) a i K) X) t) (i := i) h.built.valid.delta (hh _ ((early ha).trans ht) hu)
    ?_ ?_ hm
  · intro hi;subst i;exact mean_side (v := served A (policy (Colony.residue n d) a true K) X) (c := fun u => cap A (X u)) (hs.trans ht) hp
  intro hi;subst i;rfl

end Fit

end Calendar.Island
end Competing
