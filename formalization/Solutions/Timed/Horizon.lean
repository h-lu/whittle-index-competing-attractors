module
public import Solutions.Timed.Growth

/-! A constant number of relevant stages, uniformly when the
time horizon is between fixed multiples of successive cutoffs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}
variable {A : ℕ}

structure ScaleWindow (B r n : ℕ) : Prop where
  lower : repetitions r ≤ n*B
  upper : n ≤ B*repetitions (r+1)

theorem ScaleWindow.absorb (h : ScaleWindow B r n) (hi : i*B ≤ repetitions r) : i ≤ n := by
  have hb : 0 < B := by
    have ht := (repetitions_pos _).trans_le h.lower
    exact Nat.pos_of_ne_zero (by intro he;simp [he] at ht)
  exact Nat.le_of_mul_le_mul_right (hi.trans h.lower) hb

theorem ScaleWindow.last (h : ScaleWindow B r n) (hb : B ≤ r+1) (hd : 0 < d) :
    n ≤ onset (r+2)*d := by
  apply h.upper.trans
  rw [mul_comm]
  exact ((Nat.mul_le_mul_left _ (hb.trans (period_size _))).trans
    (onset_lower (Nat.succ_pos r))).trans (Nat.le_mul_of_pos_right _ hd)

theorem early_small (A d B : ℕ) : ∀ᶠ t in atTop, ∀ n, ScaleWindow B (t+4) n →
    A*(onset t*d) ≤ n := by
  filter_upwards [eventually_ge_atTop (A*d*B)] with t ht
  intro n hn
  apply hn.absorb
  have hh : A*d*B ≤ 2^t := ht.trans Nat.lt_two_pow_self.le
  rw [show A*(onset t*d)*B = onset t*(A*d*B) by ring]
  apply le_trans (Nat.mul_le_mul (onset_le t) hh)
  rw [repetitions,← pow_add]
  exact pow_mono (by nlinarith)

theorem period_small (A d B : ℕ) : ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n →
    ∀ s, s ≤ r+1 → A*(period s*d) ≤ n := by
  filter_upwards [eventually_ge_atTop (A*d*B),eventually_ge_atTop 8] with r hr hg
  intro n hn s hs
  apply hn.absorb
  have hh : A*d*B ≤ 2^r := hr.trans Nat.lt_two_pow_self.le
  rw [show A*(period s*d)*B = period s*(A*d*B) by ring]
  apply le_trans (Nat.mul_le_mul (period_le s) hh)
  rw [← pow_add]
  exact pow_mono (by nlinarith)

theorem buffer_small (A d : ℕ) : ∀ᶠ s in atTop, ∀ n, onset s*d ≤ n →
    A*(Timer.overhead s*d) ≤ n := by
  filter_upwards [overhead_small A] with s hs
  intro n hn
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right d hs).trans hn

theorem eventual_window {P : ℕ → Prop} (h : ∀ᶠ s in atTop, P s) :
    ∀ᶠ r in atTop, ∀ s, r-4 ≤ s → P s := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (m+4)] with r hr
  exact fun s hs => hm _ (by omega)

theorem eventual_back {P : ℕ → Prop} (h : ∀ᶠ s in atTop, P s) :
    ∀ᶠ r in atTop, P (r-4) := (eventual_window h).mono fun _ hm => hm _ le_rfl

theorem real_small (he : 1 ≤ ε*A) (hε : 0 ≤ ε) (hi : A*i ≤ n) :
    (i:ℝ) ≤ ε*n := by
  have ht : (A:ℝ)*i ≤ n := by exact_mod_cast hi
  calc (i:ℝ) = 1*i := by ring
       _ ≤ ε*A*i := mul_le_mul_of_nonneg_right he (by positivity)
       _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ht hε

theorem large_choose (hε : 0 < ε) : ∃ A : ℕ, 1 ≤ ε*A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (1/ε)
  exact ⟨A,by rw [mul_comm];exact ((div_lt_iff₀ hε).mp hA).le⟩

end Competing.Calendar.Machine.Timed
