module
public import Solutions.Route.Compensation

/-! Periodic signals, indexed by raw dates. In a marker pattern
with one marker the true activated fraction in C is its indicator. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar
variable {n r t u : ℕ} {B : Board n}

def cyclic {X : Type*} (n : ℕ) (f : ℕ → X) :=
  ∀ ⦃t u⦄, t ≡ u [MOD period n] → f t = f u

theorem multiple (n) : span n ≡ 0 [MOD period n] :=
  Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)

theorem later (n t) : t+span n ≡ t [MOD period n] := by
  simpa using (multiple n).add_left t

theorem back_same (ht : span n ≤ t) (hu : span n ≤ u)
    (h : t ≡ u [MOD period n]) (k : Step n) :
    back t k ≡ back u k [MOD period n] :=
  (Nat.ModEq.refl (ticks k)).add_right_cancel
    (by rw [(back_bounds t k ht).2.2,(back_bounds u k hu).2.2];exact h)

theorem back_equiv (ht : span n ≤ t) {k : Step n} (hr : r < period n) :
    back t k ≡ 0 [MOD period n] → t ≡ r [MOD period n] → residue k = r := by
  intro he ht'
  exact reaches.res (u := 0) (by rw [reaches,zero_add];exact ht') hr ht he

theorem prev_marker (ht : span n ≤ t) {k : Step n} (h : residue k = r)
    (hr : t ≡ r [MOD period n]) : back t k ≡ 0 [MOD period n] := by
  have hh := reached (k := k) ht
  unfold reaches at hh
  rw [h] at hh
  exact (Nat.ModEq.refl r).add_right_cancel (by rw [zero_add];exact hh.symm.trans hr)

def full (n t : ℕ) : ℝ := if t ≡ 0 [MOD period n] then 1 else 0

theorem full_unit (n t) : full n t ∈ Set.Icc (0:ℝ) 1 := by unfold full;split <;> norm_num

theorem full_cyclic (n) : cyclic n (full n) := by
  intro t u he
  unfold full
  exact if_congr ⟨he.symm.trans,he.trans⟩ rfl rfl

theorem full_recent (ht : span n ≤ t) (k : Step n) :
    full n (back t k) = if residue k = t % period n then 1 else 0 := by
  unfold full
  have hh := (Nat.mod_modEq t (period n)).symm
  exact if_congr ⟨fun h => back_equiv ht (Nat.mod_lt _ (length_pos n)) h hh,
    fun he => prev_marker ht he hh⟩ rfl rfl

theorem mean_full (ht : span n ≤ t) : mean n (full n) t = full n t := by
  have he (k : Step n) (hk : k ∈ samples n) : full n (back t k) = full n t :=
    full_cyclic n (back_parent ht hk).same
  rw [mean,sum_congr rfl he,sum_const,nsmul_eq_mul,sample_count]
  push_cast;ring

theorem full_loss (B : Board n) (ht : span n ≤ t) (hr : r < period n)
    (he : t ≡ r [MOD period n]) {x : ℝ}
    (hv : ∀ k : Step n, residue k = r → B.damp k 1 = x/2000) (hp : 0 < r) :
    B.loss (full n) t = x := by
  have hz (k : Step n) : B.damp k (full n (back t k)) = if residue k = r then x/2000 else 0 := by
    rw [full_recent ht,show t%period n = r from Eq.trans he (Nat.mod_eq_of_lt hr)]
    split
    next h => exact hv _ h
    exact zero_off ..
  simp only [Board.loss,hz,← sum_filter,sum_const,nsmul_eq_mul,residue_count n r hr hp]
  push_cast;ring

theorem full_base (B : Board n) (ht : span n ≤ t) (hr : r < period n)
    (he : t ≡ r [MOD period n]) {x : ℝ}
    (hv : ∀ k : Step n, residue k = r → B.damp k 1 = x/2000) (hp : 0 < r) (β) :
    B.base (full n) β t = B.δ - β + x := by
  have hn : ¬t ≡ 0 [MOD period n] :=
    fun hz => hp.ne' ((he.symm.trans hz).eq_of_lt_of_lt hr (length_pos _))
  rw [Board.base,full_loss B ht hr he hv hp,mean_full ht,full,ite_eq_right hn,mul_zero,sub_zero]

end Competing.Calendar
