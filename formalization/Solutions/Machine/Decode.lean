module
public import Solutions.Machine.Range

/-! At the true offset all gates are saturated by endpoint
separation. Earlier and later offsets contribute nothing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine
open Filter Topology
variable {x d : ℝ} {h s j e : ℕ} {u v : Analog}


theorem test_low (hv : u.val ≤ v.val) (s) :
    dilate (remove u v) s = clip 0 := by
  rw [dilate,remove_val,max_eq_right (sub_nonpos.mpr hv),mul_zero]

theorem test_high (hv : v.val+1/(2:ℝ)^s ≤ u.val) :
    dilate (remove u v) s = clip 1 := by
  apply Subtype.ext
  rw [clip_one,dilate,clip_val,remove_val]
  exact read_one ((div_le_iff₀' (by positivity)).mp
    (le_max_of_le_left (by linarith : 1/(2:ℝ)^s ≤ u.val-v.val)))

theorem compare_low (hl : u.val ≤ (endpoint s (e-1)).val ∨ (endpoint s e).val ≤ u.val) :
    compare s e u = clip 0 := by
  rcases hl with hl|hl
  · rw [compare,test_low hl,min_eq_left (bottom _)]
  rw [compare,test_low hl,min_eq_right (bottom _)]

theorem boundary_lower (e) : 3/5 < boundary e := by
  refine lt_of_lt_of_le ?_ (boundary_increasing.monotone (Nat.zero_le _))
  rw [boundary]
  norm_num
  linarith [core_range.1]

theorem mask_off (hu : Loaded u h x) (hx : Far x d) (hd : 0 < d)
    (hs : 1/(2:ℝ)^s ≤ 1/10) (hs' : 2*(1/(2:ℝ)^s) ≤ d) (he : 1 ≤ e)
    (hn : programAt x ≠ e) :
    mask s e u = clip 0 := by
  refine le_antisymm (peak_le (fun j _ => le_of_eq (compare_low ?_))) (bottom _)
  have hl := (endpoint_bounds s (e-1)).1
  have hr := (endpoint_bounds s e).2
  rcases lt_trichotomy j h with hj|rfl|hj
  · left;linarith [hu.early hj,boundary_lower (e-1)]
  · rw [hu.exact]
    by_cases ht : boundary (e-1) < x
    · right
      exact hr.trans (le_of_not_gt fun hm => hn (inCell.correct ⟨he,ht,hm⟩).2)
    have hv := hx.point (e-1)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))] at hv
    left;linarith
  right;rw [hu.late hj];linarith [boundary_lt e,core_range.2]

theorem mask_on (hu : Loaded u h x) (hx : Far x d) (hh : h ≤ s)
    (hs' : 2*(1/(2:ℝ)^s) ≤ d) (he : inCell e x) :
    mask s e u = clip 1 := by
  refine le_antisymm (ceiling _) (le_trans ?_ (le_peak (Nat.lt_succ_of_le hh)))
  have hl : (endpoint s (e-1)).val+1/(2:ℝ)^s ≤ (dilate u h).val := by
    rw [hu.exact];linarith [hx.left he.2.1,(endpoint_bounds s (e-1)).2,
      show 0 < 1/(2:ℝ)^s by positivity]
  have hr : (dilate u h).val+1/(2:ℝ)^s ≤ (endpoint s e).val := by
    rw [hu.exact];linarith [hx.right he.2.2,(endpoint_bounds s e).1]
  rw [compare,test_high hl,test_high hr,min_self]

def desired (s e : ℕ) := if e = 0 then 0 else score e s

theorem select_exact (hu : Loaded u h x) (hx : Far x d) (hd : 0 < d) (hh : h ≤ s)
    (hs : 1/(2:ℝ)^s ≤ 1/10) (hs' : 2*(1/(2:ℝ)^s) ≤ d)
    (he : programAt x ≤ s) (hc : countOnes (programAt x) s = score (programAt x) s) :
    select s u = encoded (desired s (programAt x)) := by
  apply le_antisymm
  · refine peak_le fun k _ => ?_
    by_cases hk : programAt x = k+1
    · rw [← hk,hc,desired,ite_eq_right (by omega : programAt x ≠ 0)]
      exact min_le_right ..
    rw [mask_off hu hx hd hs hs' (by omega) hk,min_eq_left (bottom _)]
    exact bottom _
  cases ht : programAt x with
  | zero =>
    change encoded 0 ≤ _
    exact (show encoded 0 = clip 0 from Subtype.ext clip_zero.symm).trans_le (bottom _)
  | succ k =>
    rw [ht] at hc he
    refine le_trans ?_ (le_peak (show k < s by omega))
    change _ ≤ min (mask s (k+1) u) _
    rw [mask_on hu hx hh hs' ((code_iff (by omega)).mpr ht),min_eq_right (ceiling _),hc]
    exact le_rfl

end Competing.Calendar.Machine
