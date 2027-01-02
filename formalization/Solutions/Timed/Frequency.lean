module
public import Solutions.Timed.Assemble

/-! Both uniform frequency statements for the digital machine.
Any nonnegative weight majorizing the indicated dates is allowed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

theorem fraction_step (a e s) :
    |fraction a e (s+1)-fraction a e s| ≤ 1/((s:ℝ)+1) := by
  have h := (Rat.cast_le (K := ℝ)).mpr ((Tape.h_bounds e).2 s)
  unfold Tape.rate at h
  cases a
  · simp only [fraction,Bool.false_eq_true,ite_false,sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    simpa using h
  simpa [fraction] using h

theorem fraction_walk (a e) (hi : i ≤ j)
    (h : ∀ k, i ≤ k → 1/((k:ℝ)+1) ≤ ε) :
    |fraction a e j-fraction a e i| ≤ ((j:ℝ)-i)*ε := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hl := abs_sub_le (fraction a e (j+1)) (fraction a e j) (fraction a e i)
    push_cast
    linarith [(fraction_step a e j).trans (h j hj)]

theorem near_stage (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ s, r-4 ≤ s → s ≤ r+1 → ∀ a e,
      fraction a e r ≤ fraction a e s + ε := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (by positivity : 0 < ε/5))
  filter_upwards [eventual_window h] with r hr
  intro s hs hu a e
  rcases le_total s r with ht|ht
  · have hm := (abs_le.mp (fraction_walk a e ht
      (fun k hk => (hr k (hs.trans hk)).le))).2
    have hh : (r:ℝ) ≤ s+4 := by exact_mod_cast (show r ≤ s+4 by omega)
    nlinarith
  have hm := (abs_le.mp (fraction_walk a e ht
    (fun k hk => (hr k (by omega)).le))).1
  have hh : (s:ℝ) ≤ r+1 := by exact_mod_cast hu
  nlinarith

theorem frequent (B K h : ℕ) (hd : 0 < d) {X : Set ℝ} (hx : IsCompact X)
    (hc : ∀ x ∈ X, x ∉ boundaries) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n → ∀ x ∈ X, ∀ v, Loaded v h x →
      ∀ (a : Bool) (w : ℕ → ℝ), (∀ t, 0 ≤ w t) → (∀ t, Holds d K v t a → 1 ≤ w t) →
        Covers w (fraction a (programAt x) r) (ε*n) n 0 n := by
  let δ := ε/21
  have hd' : 0 < δ := by unfold δ;positivity
  have hs : ∀ᶠ s : ℕ in atTop, 4 ≤ ((s:ℝ)+2)*δ := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4/δ))] with s hs
    linarith [(div_le_iff₀ hd').mp hs]
  filter_upwards [late_cover B hd hd',near_stage hd',eventual_window (chosen_late hx hc h),
    eventual_window hs,eventually_ge_atTop (2*K+5)] with r hl hg hv hs hr
  intro n hn x hx v hv' a w hw hon
  let p := fraction a (programAt x) r
  have ht := hl n hn w (p-2*δ) hw (by linarith [(show p ≤ 1 from (fraction_unit ..).2)])
    (fun s hi hu j hj => period_lower a (by omega) hj hd (hv s hi x hx v hv') hw hon
      ((show 2*K ≤ s by omega).trans (weight_ge s)) (hs s hi) (hg s hi hu _ _))
  refine ⟨by positivity,?_⟩
  intro i j hi hj hu hn'
  have he : (j:ℝ) ≤ n := by exact_mod_cast hu
  have hb := ht.lower i j hi hj hu hn'
  change ((j:ℝ)-i)*p ≤ _
  unfold δ at *
  nlinarith

theorem compulsory (B K : ℕ) (hd : 0 < d) :
    ∀ᶠ r in atTop, ∀ n, ScaleWindow B r n → ∀ (a : Bool) (w : ℕ → ℝ),
      (∀ t, 0 ≤ w t) → (∀ t, (∀ v, Holds d K v t a) → 1 ≤ w t) →
        (n:ℝ) ≤ 16*((r:ℝ)+3)*mass w (n/2) (3*n/4) := by
  filter_upwards [late_cover B hd (by norm_num : (0:ℝ) < 1/304),
    eventually_ge_atTop (4*K+5),eventually_ge_atTop (16*B)] with r hl hr hb
  intro n hn a w hw hon
  have ht := hl n hn (fun t => 2*((r:ℝ)+3)*w t) 1
    (fun t => mul_nonneg (by positivity) (hw t)) le_rfl
    (fun s hi hu j hj => anchor_period a (by omega) hj hd hw hon
      ((show 4*K ≤ s by omega).trans (weight_ge s)) hu)
  have hv := ht.lower (n/2) (3*n/4) (by omega) (by omega) (by omega) (by omega)
  rw [mass,← mul_sum,← mass] at hv
  have hn' : 16 ≤ n := hn.absorb (hb.trans
    (le_trans (show r ≤ r^2 by nlinarith) Nat.lt_two_pow_self.le))
  have hi : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hj : 3*(n:ℝ) ≤ 4*((3*n/4:ℕ):ℝ)+3 := by exact_mod_cast
    (show 3*n ≤ 4*(3*n/4)+3 by omega)
  have hs : (16:ℝ) ≤ n := by exact_mod_cast hn'
  linarith

end Competing.Calendar.Machine.Timed
