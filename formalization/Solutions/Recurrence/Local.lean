module
public import Solutions.Recurrence.Phase

/-! Local affine branches include equality on the cut hyperplanes.
We use a single doubling, repeated on recurrent points. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing
variable {d : ℕ} {c x : V d} {q r : ℝ}

def Margins (q r : ℝ) (c : V d) : Prop :=
  ∀ i, (c i = 0 ∨ 4*r < c i) ∧
    (before c i = q ∨ 4*r < |before c i - q|) ∧
    (through c i = q ∨ 4*r < |through c i - q|)

theorem small_margins (hx : simplex x) (q : ℝ) :
    ∀ᶠ n in atTop, Margins q (meshError n) x := by
  have norm : ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, 4*meshError n < a := by
    intro a ha
    have h : Tendsto (fun n => 4*meshError n) atTop (𝓝 0) := by
      simpa using meshError_tendsto.const_mul 4
    exact h.eventually (gt_mem_nhds ha)
  have gap (a : ℝ) : ∀ᶠ n in atTop, a = q ∨ 4*meshError n < |a-q| := by
    by_cases he : a = q
    · exact .of_forall fun _ => .inl he
    · exact (norm _ (abs_pos.mpr (sub_ne_zero.mpr he))).mono fun _ h => .inr h
  unfold Margins
  refine eventually_all.mpr fun i => ?_
  have h : ∀ᶠ n in atTop, x i = 0 ∨ 4*meshError n < x i := by
    rcases (hx.1 i).eq_or_lt with he|he
    · exact .of_forall fun _ => .inl he.symm
    · exact (norm _ he).mono fun _ h => .inr h
  exact h.and ((gap _).and (gap _))

def expand (c x : V d) : V d := c + (2:ℝ) • (x-c)

theorem expand_apply (c x : V d) (i : State d) : expand c x i = 2 * x i - c i := by
  simp only [expand,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

theorem tv_expand (c x y : V d) : tv (expand c x) (expand c y) = 2 * tv x y := by
  have h (i : State d) : expand c x i - expand c y i = 2*(x i - y i) := by
    rw [expand_apply,expand_apply]; ring
  simp only [tv,h,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_sum,mul_div_assoc']

theorem tv_expand_center (c x : V d) : tv (expand c x) c = 2 * tv x c := by
  simpa only [expand,abs_of_pos (by norm_num : (0:ℝ) < 2)] using tv_smul 2 x c

theorem tv_partial (x y : V d) (s : Finset (State d)) :
    |∑ i ∈ s, x i - ∑ i ∈ s, y i| ≤ 2*tv x y := by
  rw [← sum_sub_distrib,tv,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun _ _ _ => abs_nonneg _)

theorem Margins.valid (h : Margins q r c) (hc : simplex c) (hx : simplex x) (ht : tv x c < r) :
    simplex (expand c x) := by
  constructor
  · intro i
    rw [expand_apply]
    rcases (h i).1 with h0|h0
    · linarith [hx.1 i]
    · linarith [(abs_le.mp (tv_coord x c i)).1]
  · unfold mass
    simp_rw [expand_apply]
    rw [sum_sub_distrib,← mul_sum,← mass,← mass,hc.2,hx.2]
    norm_num

private theorem double_le {a b q r : ℝ} (h : a = q ∨ 4*r < |a-q|)
    (hb : |b-a| < 2*r) (hle : b ≤ q) : a ≤ q ∧ 2*b-a ≤ q := by
  rcases h with rfl|h
  · constructor <;> linarith
  rcases lt_abs.mp h with h|h <;> constructor <;> linarith [abs_lt.mp hb]

theorem Margins.cuts (h : Margins q r c) (ht : tv x c < r) {i : State d}
    (hi : Straddles q x i) : Straddles q c i ∧ Straddles q (expand c x) i := by
  have hb : |before x i - before c i| < 2*r := (tv_partial x c (Iio i)).trans_lt (by linarith)
  have hu : |-through x i - -through c i| < 2*r := by
    rw [neg_sub_neg,abs_sub_comm]
    exact (tv_partial x c (Iic i)).trans_lt (by linarith)
  have h' : -through c i = -q ∨ 4*r < |-through c i - -q| := by
    rw [neg_inj,neg_sub_neg,abs_sub_comm]
    exact (h i).2.2
  obtain ⟨hb1,hb2⟩ := double_le (h i).2.1 hb hi.1
  obtain ⟨hu1,hu2⟩ := double_le h' hu (neg_le_neg hi.2)
  refine ⟨⟨hb1,neg_le_neg_iff.mp hu1⟩,?_,?_⟩
  · simpa only [before,expand_apply,sum_sub_distrib,← mul_sum] using hb2
  · have hc : q ≤ 2 * through x i - through c i := by linarith
    simpa only [through,expand_apply,sum_sub_distrib,← mul_sum] using hc

theorem Margins.fluid (h : Margins q r c) (hc : simplex c) (hx : simplex x)
    (ht : tv x c < r) (hq : q ∈ Set.Icc (0:ℝ) 1) (D : Arm d) :
    D.fluid q (expand c x) = expand (D.fluid q c) (D.fluid q x) := by
  obtain ⟨i,hi⟩ := straddles_exists hx hq.1 hq.2
  obtain ⟨hj,hk⟩ := h.cuts ht hi
  have he := h.valid hc hx ht
  have hz (j : State d) : Arm.allocation q (expand c x) j =
      2*Arm.allocation q x j - Arm.allocation q c j := by
    rw [hk.formula he,hi.formula hx,hj.formula hc]
    simp only [before,expand_apply,sum_sub_distrib,← mul_sum]
    split_ifs <;> ring
  ext j
  rw [expand_apply,Arm.fluid_apply,Arm.fluid_apply,Arm.fluid_apply]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  cases a <;> simp only [z,ite_false,Bool.false_eq_true,ite_true,hz,expand_apply] <;> ring

end Competing
