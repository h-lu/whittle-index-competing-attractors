module
public import Solutions.Decrease.Wait
public import Solutions.Barrier.Threshold

/-! Round the smaller real quota upward and the larger one downward. This produces legal common-size schedules inside the comparison interval including when a limit is an endpoint. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Real Function
open scoped Classical
namespace Competing
open Memory Colony Empirical
open Balance
namespace Decrease

open Candidate
variable {I : Segment} {q r x : ℝ} {B : Sizes}
  {d : ℕ} {C : Construction d}

theorem legal {n k : ℕ} (hn : 0 < (n:ℝ)) (hl : 0 < q) (hu : r < 1)
    (h : (k:ℝ)/n ∈ Set.Icc q r) :
    (budget n k).N = n ∧ (budget n k).alpha = (k:ℝ)/n := by
  have hp : 0 < (k:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hn).mp (hl.trans_le h.1)
  have ht : (k:ℝ) < n := (div_lt_one hn).mp (h.2.trans_lt hu)
  unfold budget
  rw [dite_eq_left (by exact_mod_cast (And.intro hp ht))]
  exact ⟨rfl,rfl⟩

theorem schedule {k : ℕ → ℕ} (hq : 0 < q) (hr : r < 1)
    (ha : ∀ᶠ n in atTop, (k n:ℝ)/n ∈ Set.Icc q r ∧ |(k n:ℝ)/n-x| ≤ 1/n) :
    ∃ B : Sizes, full B ∧ along B x ∧ ∀ᶠ n in atTop, (B n).alpha ∈ Set.Icc q r := by
  let B : Sizes := fun n => budget n (k n)
  have h : ∀ᶠ n in atTop, (B n).N = n ∧ (B n).alpha ∈ Set.Icc q r ∧
      |(B n).alpha-x| ≤ 1/n := by
    filter_upwards [ha,eventually_gt_atTop 0] with n hh hn
    obtain ⟨ht,hu⟩ := legal (by positivity : (0:ℝ) < n) hq hr hh.1
    exact ⟨ht,by dsimp only [B];rwa [hu]⟩
  have hf : full B := h.mono fun _ hh => hh.1
  refine ⟨B,hf,⟨tendsto_id.congr' (hf.mono fun _ hh => hh.symm),?_⟩,
    h.mono fun _ hh => hh.2.1⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h,((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).eventually
    (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq]
  exact hn.2.2.trans_lt he

theorem schedules (hq : 0 < q) (hr : r < 1) (hqr : q < r) :
    (∃ B : Sizes, full B ∧ along B q ∧ ∀ᶠ n in atTop, (B n).alpha ∈ Set.Icc q r) ∧
    (∃ B : Sizes, full B ∧ along B r ∧ ∀ᶠ n in atTop, (B n).alpha ∈ Set.Icc q r) := by
  have hs : ∀ᶠ n : ℕ in atTop, (1:ℝ)/n < r-q :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).eventually
      (gt_mem_nhds (sub_pos.mpr hqr))
  constructor
  · apply schedule (k := fun n => ⌊q*n⌋₊+1) hq hr
    filter_upwards [eventually_gt_atTop 0,hs] with n hn h
    have hp : 0 < (n:ℝ) := by positivity
    have hl : q ≤ ((⌊q*n⌋₊:ℝ)+1)/n :=
      (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
    have hu : ((⌊q*n⌋₊:ℝ)+1)/n ≤ q+1/n := by
      rw [add_div]
      exact add_le_add ((div_le_iff₀ hp).mpr (Nat.floor_le (by positivity))) le_rfl
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact ⟨⟨hl,by linarith only [h,hu]⟩,by linarith only [hu]⟩
  apply schedule (k := fun n => ⌊r*n⌋₊) hq hr
  filter_upwards [eventually_gt_atTop 0,hs] with n hn h
  have hp : 0 < (n:ℝ) := by positivity
  have hu := (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (hq.trans hqr).le hp.le))
  have hl := (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one (r*n)).le
  rw [add_div] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  exact ⟨⟨by linarith only [h,hl],hu⟩,by linarith only [hl]⟩

theorem limit_time (hh : exponentLaw C) (hc : ContinuousOn C.B₀ C.I.closed)
    (hq : q ∈ C.I.closed) (hb : along B q) (hi : ∀ᶠ n in atTop, (B n).alpha ∈ C.I.closed) :
    Tendsto (fun n => log (C.T₀ (B n)) / (B n).N) atTop (𝓝 (C.B₀ q)) := by
  obtain ⟨_,hh⟩ := hh
  have ht := (hc q hq).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb.2 hi)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨e,h0,h1⟩ := exists_rat_btwn (half_pos he)
  obtain ⟨N,_,hN⟩ := hh e (by exact_mod_cast h0)
  filter_upwards [hi,hb.1.eventually (eventually_ge_atTop N),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with n hn hn' he'
  refine (dist_triangle _ (C.B₀ (B n).alpha) _).trans_lt ?_
  rw [Real.dist_eq]
  exact (add_lt_add ((hN _ hn' hn).2.1.trans_lt h1) he').trans_eq (add_halves _)

theorem strict {c : ℝ} (hl : localStructure C) (hh : exponentLaw C)
    (hc : ContinuousOn C.B₀ C.I.closed)
    (hs : ∀ x : ℝ, 0 < x → x ≤ 1 →
      ∀ᶠ b in budgets C.J.closed, ∀ b' : Budget, b'.alpha ∈ C.J.closed →
      b.N = b'.N → b.alpha+2*x ≤ b'.alpha →
      x*c/3/2 ≤ log (C.T₀ b)/b.N - log (C.T₀ b')/b'.N)
    (hq : q ∈ C.I.closed) (hr : r ∈ C.I.closed) (hqr : q < r) :
    c/24*(r-q) ≤ C.B₀ q - C.B₀ r := by
  have hq' := (hl.dom hq).inside.1
  have hr' := (hl.dom hr).inside.2
  obtain ⟨⟨B,hB,hb,hi⟩,⟨D,hD,hd,hj⟩⟩ := schedules hq' hr' hqr
  have hI : Set.Icc q r ⊆ C.I.closed := Set.Icc_subset_Icc hq.1 hr.2
  have hJ := hI.trans (hl.2.1.trans C.J.inside_closed)
  have ht := (limit_time hh hc hq hb (hi.mono fun _ h => hI h)).sub
    (limit_time hh hc hr hd (hj.mono fun _ h => hI h))
  let x := (r-q)/4
  have hx : 0 < x := by unfold x;linarith
  have hx' : x ≤ 1 := by unfold x;linarith
  have hu := (uniformLarge_iff.mpr (hs x hx hx')).along hb (hi.mono fun _ h => hJ h)
  have hv := (hd.2.sub hb.2).eventually
    (le_mem_nhds (show 2*x < r-q by unfold x;linarith))
  apply ge_of_tendsto ht
  filter_upwards [hB,hD,hj,hu,hv] with n hn hn' hw he hg
  have hm := he (D n) (hJ hw) (hn.trans hn'.symm) (le_sub_iff_add_le'.mp hg)
  exact le_trans (le_of_eq (by unfold x;ring)) hm

end Decrease
end Competing
