module
public import Solutions.Window.Separation

/-! A full block of new averages shares the last original sample.
It contracts the range by at least one part in 1,000 up to the
accumulated error. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n a b t u r : ℕ} {v y : ℕ → ℝ} {l z d : ℝ}

def Box (n : ℕ) (v : ℕ → ℝ) (t : ℕ) (l z : ℝ) :=
  ∀ s, s ≤ t → t < s + blockLen n → s ≡ t [MOD period n] → v s ∈ Set.Icc l z

def Approx (n : ℕ) (v : ℕ → ℝ) (a b : ℕ) (d : ℝ) :=
  ∀ s, a < s → s ≤ b → s ≡ b [MOD period n] → |v s - mean n v s| ≤ d

theorem mean_gain (hp : Parent n t u) (ht : span n ≤ t)
    (hh : ∀ s, Parent n t s → v s ∈ Set.Icc l z) :
    mean n v t ∈ Set.Icc (l + (v u-l)/1000) (z - (z-v u)/1000) := by
  obtain ⟨k,hk,rfl⟩ := parent_step hp
  have hl := single_le_sum (f := fun j => v (back t j)-l)
    (fun j hj => sub_nonneg.mpr (hh _ (back_parent ht hj)).1) hk
  have hz := single_le_sum (f := fun j => z-v (back t j))
    (fun j hj => sub_nonneg.mpr (hh _ (back_parent ht hj)).2) hk
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sample_count] at hl hz
  push_cast at hl hz
  unfold mean;constructor <;> linarith

theorem Box.self (h : Box n v t l z) : v t ∈ Set.Icc l z :=
  h t le_rfl (Nat.lt_add_of_pos_right (block_pos n)) Nat.ModEq.rfl

theorem Box.extend (h : Box n v a l z) (he : Approx n v a b d)
    (ha : span n ≤ a) (hd : 0 ≤ d) (hab : a ≡ b [MOD period n])
    (hr : a < r + blockLen n) (hb : r ≤ b) (hs : r ≡ a [MOD period n]) :
    v r ∈ Set.Icc (l-((r-a:ℕ):ℝ)*d) (z+((r-a:ℕ):ℝ)*d) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases le_or_gt r a with hh|hh
    · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_mul,sub_zero,add_zero]
      exact h r hh hr hs
    have hv := abs_le.mp (he r hh hb (hs.trans hab))
    have hc (s) (hp : Parent n r s) : v s ∈ Set.Icc
        (l - (((r-a:ℕ):ℝ)-1)*d) (z + (((r-a:ℕ):ℝ)-1)*d) := by
      have hl := hp.lt
      have hm := ih s hl (by have := hp.near;omega) (hl.le.trans hb) (hp.same.trans hs)
      have hx : ((s-a:ℕ):ℝ)+1 ≤ ((r-a:ℕ):ℝ) := by exact_mod_cast (show s-a+1 ≤ r-a by omega)
      have := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hx) hd
      constructor <;> linarith [hm.1,hm.2]
    constructor
    · linarith [le_mean (by omega : span n ≤ r) fun s h => (hc s h).1]
    linarith [mean_le (by omega : span n ≤ r) fun s h => (hc s h).2]

theorem Box.contract (h : Box n v a l z) (he : Approx n v a b d)
    (ha : span n ≤ a) (hd : 0 ≤ d) (hab : a ≡ b [MOD period n])
    (hu : a + blockLen n ≤ b) :
    ∃ l' z', Box n v (a + blockLen n) l' z' ∧
      z'-l' ≤ (z-l)*999/1000 + 2*((blockLen n:ℝ)+1)*d := by
  let e := ((blockLen n:ℝ)+1)*d
  refine ⟨l+(v a-l)/1000-e,z-(z-v a)/1000+e,?_,by unfold e; linarith⟩
  intro s hs hs' hsa
  have hw : s ≡ a [MOD period n] := hsa.trans (by
    unfold blockLen; exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (period n) 1000)).add_left a).trans
      (by rw [add_zero]))
  have ht : a < s := by omega
  have hp : Parent n s a := ⟨ht,hs,hw.symm⟩
  have hc (r) (hr : Parent n s r) :
      v r ∈ Set.Icc (l-(blockLen n:ℝ)*d) (z+(blockLen n:ℝ)*d) := by
    have hm := h.extend he ha hd hab (by have := hr.near;omega) (hr.lt.le.trans (hs.trans hu))
      (hr.same.trans hw)
    have hh : ((r-a:ℕ):ℝ) ≤ blockLen n := by exact_mod_cast (show r-a ≤ blockLen n by have := hr.lt;omega)
    have := mul_le_mul_of_nonneg_right hh hd
    exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hg := mean_gain hp (by omega) hc
  have hv := abs_le.mp (he s ht (by omega) (hw.trans hab))
  unfold e
  constructor <;> linarith [hg.1,hg.2,mul_nonneg (Nat.cast_nonneg (α := ℝ) (blockLen n)) hd]

theorem Approx.previous (he : Approx n v a b d) (ht : t ≤ b)
    (hs : t ≡ b [MOD period n]) : Approx n v a t d :=
  fun s h1 h2 h3 => he s h1 (h2.trans ht) (h3.trans hs)

theorem Approx.drop (he : Approx n v a b d) (ht : a ≤ t) : Approx n v t b d :=
  fun s h1 => he s (ht.trans_lt h1)

theorem earlier_phase (ha : blockLen n ≤ t) :
    t - blockLen n ≡ t [MOD period n] := by
  apply (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
  rw [Nat.sub_sub_self ha]; exact dvd_mul_left ..

end Competing.Calendar
