module
public import Solutions.Costs.Change

/-! Integer tables with two prescribed margins. Rounding down and filling
the deficits loses at most one row width plus one in any cell, which
suffices for the logarithmic error estimate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
variable {I J : Type*} [Fintype I] [Fintype J] {r : I → ℕ} {c : J → ℕ}
  {t : I → J → ℕ} {N : ℕ}

structure NatTable (r : I → ℕ) (c : J → ℕ) (t : I → J → ℕ) : Prop where
  row : ∀ i, ∑ j, t i j = r i
  col : ∀ j, ∑ i, t i j = c j

namespace NatTable

theorem bound (h : NatTable r c t) (i j) : t i j ≤ r i :=
  (single_le_sum (f := t i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (h.row i)

theorem dec (hr : ∑ i, r i = N+1) : ∃ r' : I → ℕ, ∃ a : I,
    ∑ i, r' i = N ∧ ∀ i, r' i + (if i = a then 1 else 0) = r i := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (hr.trans_ne (Nat.succ_ne_zero _))
  let p := fun i => if i = a then 1 else 0
  have hp (i) : p i ≤ r i := by
    by_cases hi : i = a
    · subst i; simp [p,show 1 ≤ r a by omega]
    · simp [p,hi]
  refine ⟨fun i => r i - p i,a,?_,fun i => Nat.sub_add_cancel (hp i)⟩
  rw [sum_tsub_distrib _ (fun i _ => hp i),hr]
  simp [p]

theorem exists_of_total (hr : ∑ i, r i = N) (hc : ∑ j, c j = N) : ∃ u, NatTable r c u := by
  induction N generalizing r c with
  | zero =>
    have h (i) : r i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hr)
    have h' (j) : c j = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hc)
    exact ⟨fun _ _ => 0,by simp [h],by simp [h']⟩
  | succ n ih =>
    obtain ⟨r',a,hs,he⟩ := dec hr
    obtain ⟨c',b,hs',he'⟩ := dec hc
    obtain ⟨u,hu⟩ := ih hs hs'
    refine ⟨fun i j => u i j + if i = a ∧ j = b then 1 else 0,fun i => ?_,fun j => ?_⟩
    · by_cases hi : i = a <;> simpa [sum_add_distrib,hi,hu.row] using he i
    · by_cases hj : j = b <;> simpa [sum_add_distrib,hj,hu.col] using he' j

theorem normalized (h : NatTable r c t) (N : ℕ) :
    Coupled (fun i => (r i:ℝ)/N) (fun j => (c j:ℝ)/N) (fun i j => (t i j:ℝ)/N) := by
  refine ⟨fun _ _ => by positivity,fun i => ?_,fun j => ?_⟩
  · rw [← sum_div,← Nat.cast_sum,h.row]
  · rw [← sum_div,← Nat.cast_sum,h.col]

theorem round {u : I → J → ℝ} (hn : 0 < N)
    (h : Coupled (fun i => (r i:ℝ)/N) (fun j => (c j:ℝ)/N) u) :
    ∃ t, NatTable r c t ∧ ∀ i j, |u i j - (t i j:ℝ)/N| ≤ (Fintype.card J + 1:ℝ)/N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  let f := fun i j => ⌊(N:ℝ) * u i j⌋₊
  have hl (i j) : (f i j:ℝ) ≤ N * u i j := Nat.floor_le (mul_nonneg hN.le (h.pos _ _))
  have hu (i j) : N * u i j ≤ (f i j:ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hd (i) : ∑ j, (N:ℝ) * u i j = (r i:ℝ) := by rw [← mul_sum,h.row,mul_div_cancel₀ _ hN.ne']
  have he (j) : ∑ i, (N:ℝ) * u i j = (c j:ℝ) := by rw [← mul_sum,h.col,mul_div_cancel₀ _ hN.ne']
  have hr (i) : ∑ j, f i j ≤ r i := by
    exact_mod_cast (sum_le_sum (s := univ) fun j _ => hl i j).trans_eq (hd i)
  have hc (j) : ∑ i, f i j ≤ c j := by
    exact_mod_cast (sum_le_sum (s := univ) fun i _ => hl i j).trans_eq (he j)
  have hk (i) : r i ≤ ∑ j, f i j + Fintype.card J := by
    have hb := (hd i).symm.trans_le (sum_le_sum (s := univ) fun j _ => hu i j)
    rw [sum_add_distrib] at hb
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hb
    exact_mod_cast hb
  have ht : ∑ i, r i = ∑ j, c j := by
    have hg := h.total
    rw [← sum_div,← sum_div,div_left_inj₀ hN.ne'] at hg
    exact_mod_cast hg
  have hb : (∑ j, (c j - ∑ i, f i j)) = ∑ i, (r i - ∑ j, f i j) := by
    rw [sum_tsub_distrib _ (fun j _ => hc j),sum_tsub_distrib _ (fun i _ => hr i),ht,sum_comm]
  obtain ⟨w,hw⟩ := exists_of_total rfl hb
  refine ⟨fun i j => w i j + f i j,⟨fun i => ?_,fun j => ?_⟩,fun i j => ?_⟩
  · rw [sum_add_distrib,hw.row,Nat.sub_add_cancel (hr i)]
  · rw [sum_add_distrib,hw.col,Nat.sub_add_cancel (hc j)]
  · have hb' := hw.bound i j
    have hw' : (w i j:ℝ) ≤ Fintype.card J := by
      exact_mod_cast hb'.trans (Nat.sub_le_iff_le_add'.mpr (hk i))
    rw [sub_div' hN.ne',abs_div,abs_of_pos hN,Nat.cast_add]
    apply div_le_div_of_nonneg_right _ hN.le
    have hg := Nat.cast_nonneg (α := ℝ) (w i j)
    apply abs_le.mpr
    constructor <;> linarith [hl i j,hu i j]

end NatTable
end Competing
