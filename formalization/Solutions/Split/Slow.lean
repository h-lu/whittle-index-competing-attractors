module
public import Solutions.Split.Hard

/-! Exponential lower tests and the effect of subtracting a faster
decaying term. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Real Finset
open scoped Classical
namespace Competing
variable {B : Sizes} {x y : ℕ → ℝ} {q : ℝ}

def slow (B : Sizes) (x : ℕ → ℝ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (B n).decay c ≤ x n

namespace slow

theorem positive (h : slow B x) : ∀ᶠ n in atTop, 0 < x n :=
  (h 1 one_pos).mono fun n hn => ((B n).decay_pos _).trans_le hn

theorem not_exp (h : slow B x) : ¬expSmall B x := by
  intro he
  obtain ⟨c,hc,hc'⟩ := he.get
  obtain ⟨n,hn,ht⟩ := (hc'.and (h _ (half_pos hc))).exists
  exact ((B n).decay_anti (half_lt_self hc)).not_ge (ht.trans hn)

theorem log_limit (h : slow B x) (hB : along B q) {C : ℝ} (hb : ∀ᶠ n in atTop, x n ≤ C) :
    Tendsto (fun n => -log (x n) / (B n).N) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hg : Tendsto (fun n => (B n).decay c) atTop atTop := by
      simpa using hB.grow (neg_pos.mpr hc)
    filter_upwards [hg.eventually (eventually_gt_atTop C),hb,h.positive] with n hn h' hp
    change c < Arm.negLog (B n) (x n)
    by_contra! hf
    have he := ((B n).decay_anti.antitone hf).trans_eq (Arm.decay_log hp _)
    exact hn.not_ge (he.trans h')
  · intro c hc
    filter_upwards [h _ (half_pos hc),h.positive] with n hn hp
    exact lt_of_le_of_lt (Budget.decrease (hn.trans_eq (Arm.decay_log hp _).symm)) (half_lt_self hc)

theorem sub (h : slow B x) (hB : along B q) (hy : expSmall B y)
    {g : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hg : ∀ᶠ n in atTop, a*x n - y n ≤ g n) : slow B g := by
  obtain ⟨b,hb,ht⟩ := hy.get
  intro c hc
  let u := min b c / 2
  have hu : 0 < u := half_pos (lt_min hb hc)
  have hu1 : u+u ≤ b := by unfold u; rw [add_halves]; exact min_le_left ..
  have hu2 : u+u ≤ c := by unfold u; rw [add_halves]; exact min_le_right ..
  filter_upwards [h u hu,hg,ht,(hB.decay hu).eventually (gt_mem_nhds (half_pos ha))]
    with n hn hg' ht' he
  have hh := ((B n).decay_anti.antitone hu2)
  have hb' := ht'.trans ((B n).decay_anti.antitone hu1)
  rw [Budget.decay_add] at hh hb'
  linarith [mul_le_mul_of_nonneg_left hn ha.le,
    mul_le_mul_of_nonneg_right he.le ((B n).decay_pos u).le]

end slow
variable {d : ℕ} {A : RationalArm d} {p : V d}

theorem simplex.approxCells (hp : simplex p) (hB : along B q) :
    ∃ y : (n : ℕ) → Cell d (B n), Tendsto (fun n => Cell.pt (y n)) atTop (𝓝 p) := by
  choose y hy using fun n => hp.roundCell (B n)
  refine ⟨y,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := (hB.N.const_div_atTop d).const_mul 2
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun n => ?_
  have hm := tv_norm (Cell.pt (y n)) p
  rw [tv_symm] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (hy n) (by norm_num))

theorem RationalArm.good.zero_atom (h : A.good) (hq : inDomain A.real q)
    (hp : simplex p) (hz : A.real.rate q p = 0) (hB : along B q)
    (ι : (n : ℕ) → Initial d (B n)) {y : (n : ℕ) → Cell d (B n)}
    (hy : Tendsto (fun n => Cell.pt (y n)) atTop (𝓝 p)) :
    slow B (fun n => A.real.massAt (ι n) (y n)) := by
  have hr : Tendsto (fun n => A.real.rate q (Cell.pt (y n))) atTop (𝓝 0) := by
    rw [← hz]
    exact ((h.rate_continuous hq) _ hp).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
        (.of_forall fun n => (y n).simplex))
  intro c hc
  filter_upwards [h.error hq hB (half_pos hc),hr.eventually (gt_mem_nhds (half_pos hc))]
    with n he hn
  have ht : |Arm.negLog (B n) (A.real.massAt (ι n) (y n)) - A.real.rate q (Cell.pt (y n))| ≤ c/2 :=
    he _ _ (y n).valid
  exact ((B n).decay_anti.antitone (show Arm.negLog (B n) (A.real.massAt (ι n) (y n)) ≤ c
    by linarith [abs_le.mp ht])).trans_eq (Arm.decay_log (h.atom_pos (y n).valid _) _)

end Competing
