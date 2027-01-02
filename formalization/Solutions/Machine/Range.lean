module
public import Solutions.Machine.Select

/-! Uniform separation from all endpoints simultaneously,
including the accumulation boundary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Filter Topology
variable {x d : ℝ} {h s j e : ℕ} {u v : Analog}

theorem code_iff (he : 1 ≤ e) : inCell e x ↔ programAt x = e := by
  classical
  refine ⟨fun h => h.correct.2,fun h => ?_⟩
  simp only [programAt] at h
  split at h
  next h₁ => rw [← h];exact Nat.sInf_mem h₁
  omega

def Far (x d : ℝ) := ∀ y ∈ boundaries, d ≤ |y-x|

theorem Far.point (h : Far x d) (e) : d ≤ |boundary e-x| :=
  h _ (Set.mem_insert_of_mem _ (Set.mem_range_self e))

theorem Far.bound (hd : 0 < d) : ∃ m, ∀ x, Far x d → programAt x ≤ m := by
  obtain ⟨m,hm⟩ := (boundary_tendsto.eventually (lt_mem_nhds
    (sub_lt_self boundaryLimit hd))).exists
  refine ⟨m,fun x hx => ?_⟩
  by_contra! he
  have hh := (code_iff (by omega : 1 ≤ programAt x)).mpr rfl
  have hv := hh.2.2.trans (boundary_lt _)
  have hu := hx boundaryLimit (Set.mem_insert ..)
  rw [abs_of_pos (sub_pos.mpr hv)] at hu
  linarith [(boundary_increasing.monotone (show m ≤ programAt x-1 by omega)).trans_lt hh.2.1]

theorem far_compact {K : Set ℝ} (hk : IsCompact K) (hc : ∀ x ∈ K, x ∉ boundaries) :
    ∃ d > 0, ∀ x ∈ K, Far x d := by
  have hh : IsClosed boundaries := boundary_tendsto.isCompact_insert_range.isClosed
  obtain ⟨d,hd,hv⟩ := hk.exists_thickening_subset_open hh.isOpen_compl (fun _ h => hc _ h)
  refine ⟨d,hd,fun x hx y hy => le_of_not_gt fun hl => ?_⟩
  exact hv (Metric.mem_thickening_iff.mpr ⟨x,hx,by rwa [Real.dist_eq]⟩) hy

theorem Far.left (hx : Far x d) (h : boundary e < x) : boundary e+d ≤ x := by
  have hv := hx.point e
  rw [abs_of_neg (sub_neg.mpr h)] at hv;linarith

theorem Far.right (hx : Far x d) (h : x < boundary e) : x+d ≤ boundary e := by
  have hv := hx.point e
  rw [abs_of_pos (sub_pos.mpr h)] at hv;linarith

structure Loaded (u : Analog) (h : ℕ) (x : ℝ) : Prop where
  band : x ∈ Set.Icc (3/5:ℝ) (4/5)
  ratio : u.val = x / 2^h

theorem Loaded.early (hu : Loaded u h x) (hj : j < h) : (dilate u j).val ≤ 2/5 := by
  have hp : 0 < x := by linarith [hu.band.1]
  have hh : (2:ℝ)^j * 2 ≤ 2^h := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hv : 2^j*u.val ≤ 2/5 := by
    rw [hu.ratio,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu.band.2 (show (0:ℝ) ≤ 2^j by positivity)]
  rw [dilate,clip_val,read_of_mem ⟨by rw [hu.ratio];positivity,by linarith⟩]
  exact hv

theorem Loaded.late (hu : Loaded u h x) (hj : h < j) : (dilate u j).val = 1 := by
  have hh : (2:ℝ)^h * 2 ≤ 2^j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hj
  refine read_one ?_
  rw [hu.ratio,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu.band.1 (show (0:ℝ) ≤ 2^j by positivity),
    show (0:ℝ) < 2^h by positivity]

theorem Loaded.exact (hu : Loaded u h x) : (dilate u h).val = x := by
  rw [dilate,clip_val,hu.ratio,mul_div_cancel₀ _ (by positivity)]
  exact read_of_mem ⟨by linarith [hu.band.1],by linarith [hu.band.2]⟩

end Competing.Calendar.Machine
