module
public import Solutions.Assembly.Pickup

/-! A full selection window always contains a high-weight copy.
All other contributing copies have nearby program times. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}

theorem nearby (L l j : ℕ) (hL : 8 ≤ L) (hj : j < L) :
    (l-3-j)/L ≤ l/L ∧ l/L ≤ (l-3-j)/L+2 := by
  have hp : 0 < L := by omega
  refine ⟨Nat.div_le_div_right (by omega),?_⟩
  have ht := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((l-3-j)/L))
  have hu : l/L < (l-3-j)/L+2+1 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul] at ht
    rw [Nat.succ_mul,add_mul]
    omega
  omega

theorem picked_index (hl : S.cycles+2 ≤ l) (hk : k = 4 ∨ k = 5) :
    ∃ (m : ℕ) (j : Fin S.cycles), l-3-j.val = k+1+m*S.cycles ∧
      m ≤ l/S.cycles ∧ l/S.cycles ≤ m+2 := by
  let u := l-3-(k+1)
  let j : Fin S.cycles := ⟨u%S.cycles,Nat.mod_lt _ S.cycles_pos⟩
  let m := u/S.cycles
  have he : u = j.val + m*S.cycles := by unfold j m;simp [mul_comm,Nat.mod_add_div]
  have ha : k+1 < S.cycles := by have := S.cycles_size;omega
  have hg : l-3-j.val = k+1+m*S.cycles := by unfold u at he;omega
  have ht := nearby S.cycles l j.val S.cycles_size j.isLt
  rw [hg,Nat.add_mul_div_right _ _ S.cycles_pos,Nat.div_eq_of_lt ha,zero_add] at ht
  exact ⟨m,j,hg,ht⟩

theorem discount_mono : Antitone discount :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def Seen (S : Spec I) (z : S.Trace) (l : ℕ) (a : Bool) :=
  discount (l/S.cycles) ≤ z l (emit a) ∧ z l (emit (!a)) = 0

namespace Powered
variable (H : S.Powered z d t x)
include H

theorem selected {i} (hl : S.cycles+2 ≤ l)
    (h : ∀ j, j ≤ l/S.cycles → l/S.cycles ≤ j+2 → S.contents x j (S.out i) = 1) :
    discount (l/S.cycles) ≤ z l (emit i) := by
  obtain ⟨k,hk,hw⟩ := H.best
  obtain ⟨m,j,he,hm,hu⟩ := picked_index hl hk
  rw [H.window_value hl]
  apply (discount_unit _).read.symm.trans_le
  apply read_mono
  apply le_trans (discount_mono hm)
  refine le_trans ?_ (single_le_sum (f := fun j : Fin S.cycles => S.sample (z (l-3-j.val)) i)
    (fun _ _ => le_min (H.vector ..).1 (mul_nonneg (by norm_num) (H.vector ..).1)) (mem_univ j))
  rw [he,H.high hk hw (h _ hm hu)]

theorem unselected {i} (hl : S.cycles+2 ≤ l)
    (h : ∀ j, j ≤ l/S.cycles → l/S.cycles ≤ j+2 → S.contents x j (S.out i) = 0) :
    z l (emit i) = 0 := by
  rw [H.window_value hl,Finset.sum_eq_zero,uz.read]
  intro j _
  have ht := nearby S.cycles l j.val S.cycles_size j.isLt
  exact H.low (h _ ht.1 ht.2)

theorem seen {i} (hl : S.cycles+2 ≤ l)
    (h : ∀ j, j ≤ l/S.cycles → l/S.cycles ≤ j+2 →
      S.contents x j (S.out i) = 1 ∧ S.contents x j (S.out (!i)) = 0) :
    S.Seen z l i :=
  ⟨H.selected hl (fun j ha hb => (h j ha hb).1),
    H.unselected hl (fun j ha hb => (h j ha hb).2)⟩

end Powered
end Spec
end Competing.Calendar.Assembly
