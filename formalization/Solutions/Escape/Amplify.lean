module
public import Solutions.Escape.Shifted

/-! A single deficit in one sample propagates to every following
window. Eventually all samples in each window have a common
positive deficit. The strict gain then implies finite extinction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

variable {z : ℕ → ℝ} {b e : ℝ} {k : ℕ}

theorem one_gap (ht : span n ≤ t) (hk : Parent n t k)
    (hu : ∀ r, Parent n t r → z r ≤ b) (hd : z k + e ≤ b) :
    mean n z t + e/1000 ≤ b := by
  obtain ⟨i,hi,hi'⟩ := parent_step hk
  have hh := single_le_sum (s := samples n) (f := fun j => b-z (back t j))
    (fun j hj => sub_nonneg.mpr (hu _ (back_parent ht hj))) hi
  rw [hi',sum_sub_distrib,sum_const,nsmul_eq_mul,sample_count] at hh
  push_cast at hh
  unfold mean;linarith

theorem gap_extinct (hk : span n ≤ k) (hd : 0 < (δ:ℝ)) (he : 0 < e)
    (hz : ∀ t, z t ≤ 1)
    (h0 : ∀ t < k, t ≡ k [MOD period n] → z t = b)
    (hp : ∀ t ≥ k, t ≡ k [MOD period n] → 0 < z t)
    (hu : ∀ t ≥ k, t ≡ k [MOD period n] →
      z t + (if t = k then e else 0) ≤
        mean n z t + 2*(δ:ℝ)*(mean n z t-b)) : False := by
  let d := e/1000
  have hpos : 0 < d := by unfold d;positivity
  have hmean : mean n z k = b := mean_flat hk fun _ h => h0 _ h.lt h.same
  have hfirst := hu k le_rfl Nat.ModEq.rfl
  rw [hmean,sub_self,mul_zero,add_zero,ite_eq_left rfl] at hfirst
  have h1 (t) (ht : k ≤ t) (hh : t ≡ k [MOD period n]) :
      z t + d ≤ b ∧ (k < t → mean n z t + d ≤ b) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases ht.eq_or_lt with rfl|h
      · exact ⟨by unfold d;linarith,fun h => (lt_irrefl _ h).elim⟩
      have h2 : mean n z t + d ≤ b := by
        by_cases hnear : t ≤ k + blockLen n
        · refine one_gap (hk.trans ht) ⟨h,hnear,hh.symm⟩ ?_ hfirst
          intro r hr
          rcases lt_or_ge r k with hl|hl
          · exact (h0 _ hl (hr.same.trans hh)).le
          linarith [(ih _ hr.lt hl (hr.same.trans hh)).1]
        rw [← le_sub_iff_add_le]
        refine mean_le (hk.trans ht) fun r hr => le_sub_iff_add_le.mpr
          (ih _ hr.lt (by have := hr.near;omega) (hr.same.trans hh)).1
      have h3 := hu t ht hh
      rw [ite_eq_right h.ne',add_zero] at h3
      refine ⟨?_,fun _ => h2⟩
      linarith only [h3,h2,mul_nonpos_of_nonneg_of_nonpos hd.le
        (show mean n z t-b ≤ 0 by linarith)]
  have hδ : 0 < 2*(δ:ℝ)*d := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(2*(δ:ℝ)*d))
  let t := k+period n*(m*blockLen n+1)
  have ht : k+1+m*blockLen n ≤ t := by
    have := Nat.le_mul_of_pos_left (m*blockLen n+1) (length_pos n)
    unfold t;omega
  have ht' : t ≡ k [MOD period n] := plusPeriods ..
  refine (hp t (by omega) ht').not_ge (extinct hδ ((div_lt_iff₀ hδ).mp hm) ht
    (fun s _ _ => hz s) ?_)
  intro s hs _ he _
  have hh := he.trans ht'
  have h2 := (h1 _ (by omega) hh).2 (by omega)
  have h3 := hu s (by omega) hh
  rw [ite_eq_right (by omega),add_zero] at h3
  obtain ⟨r,hr,hr'⟩ := mean_max (show span n ≤ s by omega) z
  exact ⟨r,hr,by linarith only [h2,h3,hr',mul_le_mul_of_nonneg_left h2 hd.le]⟩

end Competing.Calendar
