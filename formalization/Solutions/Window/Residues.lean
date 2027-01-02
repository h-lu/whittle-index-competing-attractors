module
public import Solutions.Window.Stable

/-! Accounting by residue. A prefix reading above 8.1 is possible
only at an ordinary slot of a sufficiently active marker. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n t u r : ℕ} {k j : Step n} {z : ℝ} {B : Board n}

theorem residue_lt (k : Step n) : residue k < period n := Nat.mod_lt _ (length_pos _)

theorem residue_pair (hr : r < half n) (hk : residue k ≡ r [MOD half n]) :
    residue k = r ∨ residue k = half n + r := by
  have ht := residue_lt k
  unfold period at ht
  rcases lt_or_ge (residue k) (half n) with hs|hs
  · exact Or.inl (hk.eq_of_lt_of_lt hs hr)
  have hm : residue k - half n ≡ residue k [MOD half n] :=
    (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr (by rw [Nat.sub_sub_self hs])
  right;have := (hm.trans hk).eq_of_lt_of_lt (by omega) hr;omega

theorem residue_half (ht : span n ≤ t) (hk : back t k ≡ back t j [MOD half n]) :
    residue k ≡ residue j [MOD half n] := by
  have h1 := (reached (k := k) ht).reduce
  have h2 := (reached (k := j) ht).reduce
  exact hk.add_left_cancel (h1.symm.trans h2)

theorem residue_budget (D : Step n → ℝ) {x y τ : ℝ}
    (hr : 0 < r) (hr' : r < half n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (h : ∀ k, τ < D k → (residue k = r ∧ D k ≤ x/2000) ∨
      (residue k = half n + r ∧ D k ≤ y/2000)) :
    ∑ k, D k ≤ span n * τ + x + y := by
  have h₁ : r < period n := by unfold period;omega
  have h₂ : half n+r < period n := by unfold period;omega
  have hi (k) : D k ≤ τ + (if residue k = r then x/2000 else 0) +
      (if residue k = half n+r then y/2000 else 0) := by
    rcases le_or_gt (D k) τ with hl|hl
    · split_ifs <;> linarith
    rcases h k hl with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ite_eq_left ha];split <;> linarith
    rw [ite_eq_left ha];split <;> linarith
  have ht := sum_le_sum (s := univ) fun k _ => hi k
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,card_univ,span_card,residue_count n r h₁ hr,
    residue_count n _ h₂ (by omega)] at ht
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at ht
  linarith

namespace Board

theorem damp_zero (B : Board n) (hk : residue k = 0) : B.damp k z = 0 := by
  rw [damp];split
  · rfl
  next h => exact B.c_zero h hk z

theorem damp_positive (B : Board n) (hk : 0 < residue k) : B.damp k z = B.φ k z :=
  ite_eq_right fun hs => hk.ne' (Nat.mod_eq_zero_of_dvd (sampled hs))

theorem damp_strict (B : Board n) (hk : 0 < B.damp k z) :
    0 < residue k % half n := by
  apply Nat.pos_of_ne_zero
  intro he
  have hp : residue k ≡ 0 [MOD half n] := by simp [Nat.ModEq,he]
  rcases residue_pair (half_pos n) hp with h|h
  · rw [B.damp_zero h] at hk;exact lt_irrefl _ hk
  rw [add_zero] at h
  rw [B.damp_positive (by rw [h]; exact half_pos _),B.c_opposite h] at hk;exact lt_irrefl _ hk

namespace Valid
variable (h : B.Valid)
include h

theorem small_direct (hz : z ≤ 14/100)
    {i : Fin n} (hk : residue k = slot i.succ) : B.damp k z ≤ 7/2000 := by
  rw [B.damp_positive (by rw [hk];exact slot_pos _),B.c_direct hk,saturated z (by linarith),mul_zero,add_zero]
  have hh : g₁ z ≤ 7/10 := (read_mono (by linarith : 5*z ≤ 7/10)).trans_eq
    (read_of_mem (by norm_num : (7:ℝ)/10 ∈ Set.Icc 0 1))
  nlinarith [(h.levels i).2,(read_le (5*z)).1,(h.levels i).1]

theorem small_weak {i : Fin n} (hk : residue k = half n + slot i.succ) :
    B.damp k z ≤ (1/1000)/2000 := by
  rw [B.damp_positive (by rw [hk];have := half_pos n;omega),B.c_weak hk]
  linarith [mul_le_of_le_one_right h.eta.1.le (read_le z).2,h.eta.2]

end Valid
end Board
end Competing.Calendar
