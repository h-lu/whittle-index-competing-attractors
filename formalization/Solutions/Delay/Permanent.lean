module
public import Solutions.Delay.Swap

/-! The permanent interchange keeps the C block in prefix order.
Its actual activation divided by ε remains an input to the same
delayed function, even before the smaller cap is known to apply. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
variable {m p : ℕ}

theorem prefix_fill {w v u : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hu : 0 ≤ u) (z : ℝ) :
    let a := clip w z
    let b := clip v (z-w-u)
    clip w (a+b) = a ∧ clip v (a+b-w) = b ∧ a+b ∈ Set.Icc 0 (w+v) := by
  dsimp only
  have ha : 0 ≤ clip w z := le_min hw (le_max_right ..)
  have hb : 0 ≤ clip v (z-w-u) := le_min hv (le_max_right ..)
  have hc : clip w z ≤ w := min_le_left ..
  have hd : clip v (z-w-u) ≤ v := min_le_left ..
  refine ⟨?_,?_,add_nonneg ha hb,add_le_add hc hd⟩
  · rcases le_total z w with h|h
    · rw [show clip v (z-w-u) = 0 by
            rw [clip,max_eq_right (by linarith),min_eq_right hv],add_zero]
      exact (min_eq_right ((max_eq_left ha).trans_le hc)).trans (max_eq_left ha)
    have h1 : clip w z = w := min_eq_left (h.trans (le_max_left _ _))
    exact (min_eq_left ((by linarith : w ≤ clip w z + clip v (z-w-u)).trans
      (le_max_left ..))).trans h1.symm
  rcases le_total z w with h|h
  · have h1 : clip v (z-w-u) = 0 := by
      rw [clip,max_eq_right (by linarith),min_eq_right hv]
    rw [h1,add_zero]
    exact (min_eq_right ((max_eq_right (sub_nonpos.mpr hc)).trans_le hv)).trans
      (max_eq_right (sub_nonpos.mpr hc))
  have h1 : clip w z = w := min_eq_left (h.trans (le_max_left _ _))
  rw [h1,add_sub_cancel_left]
  exact (min_eq_right ((max_eq_left hb).trans_le hd)).trans (max_eq_left hb)

def alternative (m p : ℕ) := swapRank (C₂ m p) (low m p)

theorem alternative_else {i : Ctrl m} (hi : i ≠ c2 m) (q : ℝ) (x : V (size m p)) :
    byRank (alternative m p) q x i = usage q x i := by
  have h1 : place m p i ≠ C₂ m p := (place_inj m p).ne hi
  have h2 : place m p i ≠ low m p := by
    intro h
    have ht : Node.ctrl i = (first : Node m p) := num.injective h
    cases ht
  simp only [byRank,alternative,usage,opposite,swap_else (neighbors m p).2.2 h1 h2]

theorem alternative_two (q : ℝ) (x : V (size m p)) :
    byRank (alternative m p) q x (c2 m) =
      clip (widths x (c2 m)) ((q-scan m p x) - widths x (c1 m) - x (low m p)) := by
  simp only [byRank,opposite,ref_two,Bool.false_eq_true,↓reduceIte,alternative]
  change ranked _ q x (C₂ m p) = _
  rw [swap_left (neighbors m p).2.2,before_adj x (neighbors m p).2.1,
    Competing.through_eq,before_adj x (neighbors m p).1,scan_eq]
  change clip _ _ = clip (x (C₂ m p)) (_ - x (C₁ m p) - x (low m p))
  congr 1;ring

namespace Hardware
variable (A : Hardware m p) (q : ℝ) (x : V (size m p))

def vAlt := clip (1/5) (-A.y q x) +
  clip (4/5) (-A.y q x - 1/5 - x (low m p)/A.ε)

def inputs (y v : ℝ) (i : Ctrl m) :=
  if ref i then parts A.w y i else parts A.w (-v) i

theorem at_values (k : Age p) (y v : ℝ) :
    A.reading k (A.inputs y v) = A.φ k v + A.ψ k y := by
  rw [reading,sum_blocks,add_comm,ψ,signalD]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp [φ,signalC,inputs,parts,g]
  have he : ref i = true := decide_eq_true (mem_Iic.mp hi)
  simp only [inputs,parts,he,ite_true,g]

namespace Legal
variable {A q x} (h : A.Legal)
include h

theorem alt_range (hx : Competing.simplex x) (q) :
    A.vAlt q x ∈ Set.Icc (0:ℝ) 1 := by
  have hz := div_nonneg (hx.1 (low m p)) h.eps_real.le
  have hv := (prefix_fill (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num : (0:ℝ) ≤ 4/5)
    hz (-A.y q x)).2.2
  norm_num at hv
  exact hv

theorem alt_amount (hx : Competing.simplex x) (hp : A.Preset x) (q) (i) :
    byRank (alternative m p) q x i = (A.ε:ℝ) * A.inputs (A.y q x) (A.vAlt q x) i := by
  by_cases hi : i ≤ d0 m
  · have hn : i ≠ c2 m := by
      intro he;rw [he] at hi; simp [Fin.le_def,d0,c2] at hi
    rw [alternative_else hn,h.amount_eq q hx hp,inputs,ite_eq_left (show ref i = true from
      decide_eq_true hi)]
  have hz := div_nonneg (hx.1 (low m p)) h.eps_real.le
  obtain ⟨hl,hr,_⟩ := prefix_fill (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (0:ℝ) ≤ 4/5) hz (-A.y q x)
  rcases first_second hi with rfl|rfl
  · rw [alternative_else (two_ne_one m).symm,h.amount_eq q hx hp]
    simp only [inputs,parts,ref_one,Bool.false_eq_true,↓reduceIte,neg_neg,sub_zero,
      Hardware.w,h.one,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,vAlt,hl]
  rw [alternative_two,h.measure (x := x),h.measured_eq hp]
  simp only [inputs,parts,two_ne_one,ref_two,Bool.false_eq_true,↓reduceIte,neg_neg,Hardware.w,
    h.one,h.two,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,vAlt,hr]
  rw [clip_scale h.eps_real,mul_sub,mul_div_cancel₀ _ h.eps_real.ne',mul_sub,mul_neg,h.cutoff,neg_sub]

theorem alt_small (hy : -(11/10) ≤ A.y q x) (hl : 2*(A.ε:ℝ) ≤ x (low m p)) :
    A.vAlt q x = clip (1/5) (-A.y q x) := by
  have h2 := (le_div_iff₀ h.eps_real).mpr hl
  unfold vAlt
  conv_lhs => rhs; unfold clip; rw [max_eq_right (by linarith),min_eq_right (by norm_num)]
  rw [add_zero]

theorem read_alt (hx : Competing.simplex x) (hp : A.Preset x) (q k) :
    A.reading k (byRank (alternative m p) q x) =
      (A.ε:ℝ) * (A.φ k (A.vAlt q x) + A.ψ k (A.y q x)) := by
  rw [← A.at_values,reading,reading,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [h.alt_amount hx hp,mul_assoc]

end Legal
end Hardware
end Competing.Memory
