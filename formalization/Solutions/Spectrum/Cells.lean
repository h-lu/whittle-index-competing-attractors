module
public import Solutions.Spectrum.Stages
public import Mathlib.NumberTheory.Real.Irrational

/-! Open code cells, their two exterior components, and exclusion of
every boundary at each rational argument. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

theorem boundary_lt (e : ℕ) : boundary e < boundaryLimit :=
  sub_lt_self _ (by positivity)

theorem boundary_increasing : StrictMono boundary := by
  intro i j h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.add_lt_add_right h 4))) _

theorem boundary_tendsto : Tendsto boundary atTop (𝓝 boundaryLimit) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 4)
  unfold boundary
  simpa only [sub_zero,Function.comp_def] using
    (tendsto_const_nhds (x := boundaryLimit)).sub (ht.const_div_atTop 1)

theorem boundaryLimit_irr : Irrational boundaryLimit := by
  rw [boundaryLimit,one_div]
  exact irrational_sqrt_two.inv

theorem boundary_irr (e : ℕ) : Irrational (boundary e) := by
  simpa [boundary] using boundaryLimit_irr.sub_ratCast (1 / (2:ℚ)^(e+4))

def inCell (e : ℕ) (x : ℝ) :=
  1 ≤ e ∧ boundary (e-1) < x ∧ x < boundary e
def sameCell (e : ℕ) (x : ℝ) := x ∉ boundaries ∧ programAt x = e

variable {e : ℕ} {x : ℝ}

theorem inCell.only (h : inCell e x) {j : ℕ} (g : inCell j x) : j = e := by
  rcases lt_trichotomy j e with hl|hl|hl
  · exact (g.2.2.not_ge ((boundary_increasing.monotone (by omega : j ≤ e-1)).trans h.2.1.le)).elim
  · exact hl
  exact (h.2.2.not_ge ((boundary_increasing.monotone (by omega : e ≤ j-1)).trans g.2.1.le)).elim

theorem inCell.correct (h : inCell e x) : sameCell e x := by
  classical
  refine ⟨?_,?_⟩
  · rintro (he|⟨j,hj⟩)
    · exact h.2.2.not_ge ((boundary_lt e).le.trans (le_of_eq he.symm))
    rcases le_or_gt e j with hj'|hj'
    · exact h.2.2.not_ge ((boundary_increasing.monotone hj').trans_eq hj)
    exact h.2.1.not_ge (hj.symm.trans_le (boundary_increasing.monotone (by omega)))
  let S := {j | inCell j x}
  have ht : S.Nonempty := ⟨e,h⟩
  change (if S.Nonempty then sInf S else 0) = e
  rw [ite_eq_left ht]
  exact h.only (Nat.sInf_mem ht)

theorem outside_correct (h : x < boundary 0 ∨ boundaryLimit < x) : sameCell 0 x := by
  have hx (e) : x < boundary e ∨ boundaryLimit < x :=
    h.imp_left fun hl => hl.trans_le (boundary_increasing.monotone (Nat.zero_le _))
  refine ⟨?_,?_⟩
  · rintro (he|⟨e,hj⟩)
    · exact h.elim (fun hl => (hl.trans (boundary_lt _)).ne he) (fun hr => hr.ne' he)
    exact (hx e).elim (fun hl => hl.ne' hj) (fun hr => ((boundary_lt e).trans hr).ne hj)
  unfold programAt
  refine ite_eq_right ?_
  rintro ⟨e,_,h1,h2⟩
  exact (hx (e-1)).elim (fun h => h.not_ge h1.le)
    (fun hr => hr.not_ge (h2.trans (boundary_lt e)).le)

theorem cell_near {q : ℚ} :
    ∃ e, ∀ᶠ x in 𝓝 (q:ℝ), sameCell e x := by
  rcases lt_or_gt_of_ne (boundaryLimit_irr.ne_rat q) with h|h
  · exact ⟨0,(lt_mem_nhds h : ∀ᶠ x in 𝓝 (q:ℝ), boundaryLimit < x).mono
      (fun _ hx => outside_correct (Or.inr hx))⟩
  rcases lt_or_gt_of_ne ((boundary_irr 0).ne_rat q) with h0|h0
  · have hs : ∃ e, (q:ℝ) < boundary e := (boundary_tendsto.eventually (lt_mem_nhds h)).exists
    let e := Nat.find hs
    have he : (q:ℝ) < boundary e := Nat.find_spec hs
    have hp : 1 ≤ e := Nat.pos_of_ne_zero (by intro hz;rw [hz] at he;exact he.not_ge h0.le)
    have hl : boundary (e-1) < q :=
      lt_of_le_of_ne (le_of_not_gt (Nat.find_min hs (by change e-1 < e;omega)))
        ((boundary_irr _).ne_rat q)
    refine ⟨e,?_⟩
    filter_upwards [Ioo_mem_nhds hl he] with x hx
    exact inCell.correct ⟨hp,hx.1,hx.2⟩
  exact ⟨0,(gt_mem_nhds h0 : ∀ᶠ x in 𝓝 (q:ℝ), x < boundary 0).mono
    (fun _ hx => outside_correct (Or.inl hx))⟩

namespace Construction
variable {d : ℕ} (C : Construction d)

def scaleQ (q : ℚ) := 3/5 + (q - C.J.left) / (5 * (C.J.right - C.J.left))
theorem cast_scaleQ (q : ℚ) : (C.scaleQ q:ℝ) = C.ξ q := by
  simp [scaleQ,ξ]

theorem continuous_scale : Continuous C.ξ := by unfold ξ; fun_prop
theorem continuous_quotaAt : Continuous C.quotaAt := by unfold quotaAt; fun_prop

theorem quota_strict (h : C.J.nontrivial) : StrictMono C.quotaAt := by
  have he : (C.J.left:ℝ) < C.J.right := by exact_mod_cast h.2.1
  intro x y hxy
  unfold quotaAt
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr he)) _

theorem scale_strict (h : C.J.nontrivial) : StrictMono C.ξ := by
  have he : (C.J.left:ℝ) < C.J.right := by exact_mod_cast h.2.1
  intro x y hxy
  unfold ξ
  exact add_lt_add_right (div_lt_div_of_pos_right (by linarith)
    (mul_pos (by norm_num) (sub_pos.mpr he))) _

theorem scale_quota (h : C.J.nontrivial) (x : ℝ) : C.ξ (C.quotaAt x) = x := by
  have he : (C.J.left:ℝ) < C.J.right := by exact_mod_cast h.2.1
  unfold ξ quotaAt
  field_simp [(sub_pos.mpr he).ne']
  ring

theorem regular_near (q : ℚ) :
    ∃ e, ∀ᶠ x in 𝓝 (q:ℝ), sameCell e (C.ξ x) := by
  obtain ⟨e,he⟩ := cell_near (q := C.scaleQ q)
  rw [C.cast_scaleQ] at he
  exact ⟨e,C.continuous_scale.continuousAt.eventually he⟩

end Construction
end Competing
