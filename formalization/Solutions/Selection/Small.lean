module
public import Solutions.Selection.Average

/-! Exponential estimates along arbitrary, possibly noncomputable, sizes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Real Topology
namespace Competing
variable {B : Sizes} {q c : ℝ} {x y : ℕ → ℝ}

theorem along.N (hB : along B q) : Tendsto (fun n => ((B n).N:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hB.1

theorem along.decay (hB : along B q) (hc : 0 < c) :
    Tendsto (fun n => (B n).decay c) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Budget.decay,neg_mul,mul_comm c] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hB.N.const_mul_atTop hc)

theorem along.grow (hB : along B q) (hc : 0 < c) :
    Tendsto (fun n => (B n).decay (-c)) atTop atTop := by
  simpa only [Function.comp_def,Budget.decay_neg] using
    Real.tendsto_exp_atTop.comp (hB.N.const_mul_atTop hc)

theorem along.card (hB : along B q) (hc : 0 < c) (d : ℕ) :
    ∀ᶠ n in atTop, (Fintype.card (Cell d (B n)):ℝ) ≤ (B n).decay (-c) := by
  filter_upwards [hB.1.eventually (nat_large (pow_pos hc 2) ((4*d:ℝ)^2))] with n hn
  let b := B n
  have h := log_test b.one_le (Nat.cast_nonneg d) hc.le hn
  rw [Budget.decay_neg]
  apply le_trans _ (exp_le_exp.mpr ((div_le_iff₀ b.N_real).mp h))
  rw [exp_nat_mul,exp_log (by positivity)]
  exact_mod_cast Cell.card_le d b

namespace expSmall

theorem of_decay (hc : 0 < c) (h : ∀ᶠ n in atTop, x n ≤ (B n).decay c) : expSmall B x :=
  ⟨c,hc,by simpa only [Budget.decay,neg_mul,mul_comm c] using h⟩

theorem get (h : expSmall B x) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, x n ≤ (B n).decay c := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,by simpa only [Budget.decay,neg_mul,mul_comm c] using h⟩

theorem mono (hy : expSmall B y) (h : ∀ᶠ n in atTop, x n ≤ y n) : expSmall B x := by
  obtain ⟨c,hc,hb⟩ := hy.get
  exact of_decay hc ((h.and hb).mono fun _ hh => hh.1.trans hh.2)

theorem tendsto (h : expSmall B x) (hB : along B q) (hx : ∀ᶠ n in atTop, 0 ≤ x n) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := h.get
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB.decay hc) hx hc'

theorem decay (B : Sizes) (hc : 0 < c) : expSmall B (fun n => (B n).decay c) :=
  of_decay hc (.of_forall fun _ => le_rfl)

theorem scale (h : expSmall B x) (hB : along B q) {a : ℝ} (ha : 0 ≤ a) :
    expSmall B (fun n => a*x n) := by
  obtain ⟨c,hc,hc'⟩ := h.get
  apply of_decay (half_pos hc)
  filter_upwards [hc',(hB.grow (half_pos hc)).eventually (eventually_ge_atTop a)] with n hn he
  exact (mul_le_mul_of_nonneg_left hn ha).trans ((mul_le_mul_of_nonneg_right he
    ((B n).decay_pos c).le).trans_eq (by rw [← Budget.decay_add]; congr 1; ring))

theorem add (h : expSmall B x) (h' : expSmall B y) (hB : along B q) :
    expSmall B (fun n => x n + y n) := by
  obtain ⟨c,hc,hc'⟩ := h.get
  obtain ⟨a,ha,ha'⟩ := h'.get
  apply ((decay B (lt_min hc ha)).scale hB (zero_le_two (α := ℝ))).mono
  filter_upwards [hc',ha'] with n hn hh
  rw [two_mul]
  exact add_le_add (hn.trans ((B n).decay_anti.antitone (min_le_left ..)))
    (hh.trans ((B n).decay_anti.antitone (min_le_right ..)))

theorem card (h : expSmall B x) (hB : along B q) (d : ℕ) :
    expSmall B (fun n => (Fintype.card (Cell d (B n)):ℝ)*x n) := by
  obtain ⟨c,hc,hc'⟩ := h.get
  apply of_decay (half_pos hc)
  filter_upwards [hc',hB.card (half_pos hc) d] with n hn hh
  exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hh ((B n).decay_pos c).le).trans_eq
      (by rw [← Budget.decay_add]; congr 1; ring))

end expSmall
end Competing
