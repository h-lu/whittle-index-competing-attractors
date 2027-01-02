module
public import Solutions.Island.Wash

/-! Both directions with the exact complementary capacity. No replacement of full capacity by its limit in the update. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

variable {P : Plan (2*n) (memory n)} {T N K : ℕ} {i : Bool}
  {z w : Film (2*n) (memory n) N}
local notation "R" => Colony.residue n d

def orient (i : Bool) (x : ℝ) := if i then -x else x
def side (i : Bool) (c x : ℝ) := if i then c-x else x

@[simp] theorem orient_abs (i x) : |orient i x| = |x| := by cases i <;> simp [orient]

theorem side_clip (i c x) (hc : 0 ≤ c) : side i c (clip c x) = clip c (side i c x) := by
  cases i
  · rfl
  exact clip_gap hc

def probe (P : Plan (2*n) (memory n)) (d a : ℕ) (i : Bool) (K : ℕ) (z : Film (2*n) (memory n) N) :=
  showAt P (policy (Colony.residue n d) a i K) (fun _ => pool i) z

def sample (P : Plan (2*n) (memory n)) (d a : ℕ) (i : Bool) (K : ℕ) (z : Film (2*n) (memory n) N) :
    Sample :=
  let X := probe P d a i K z
  let c := fun t => cap P (X t)
  ⟨fun t => side i (c t) (served P (policy (Colony.residue n d) a i K) X t),
    c,fun t => side i (c t) (-signal P K (X t)),fun t => orient i (-Z P z t)⟩

theorem before (ht : t < a) (hr : R t) :
    (sample P d a i K z).v t = 0 := by
  dsimp only [sample]
  rw [served_eq hr,ite_eq_left ht]
  cases i <;> simp [side]

theorem action (hm : 0 < Background.mass P N) (ht : a ≤ t) (hr : R t) :
    let f := sample P d a i K z
    f.v t = clip (f.c t) (f.y t) := by
  dsimp only [sample]
  rw [served_eq hr,ite_eq_right ht.not_gt,clip_eq hm,side_clip]
  exact div_nonneg (Nat.cast_nonneg _) hm.le

theorem compare (hm : 0 < Background.mass P N) :
    crosses (sample P d a i K z) t ↔ Noise.boundary i K (probe P d a i K z t) := by
  cases i
  · exact (rise_iff hm).symm
  rw [Noise.boundary,ite_eq_left rfl,fall_iff hm]
  dsimp [crosses,sample,side]
  constructor <;> intro h <;> linarith

theorem alarm (hm : 0 < Background.mass P N) :
    exit n d a b (sample P d a i K z) ↔ Noise.alarm P R a b i K z :=
  exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (compare hm)))

theorem history (h : ∀ u, u < t → z u = w u) :
    (sample P d a i K z).v t = (sample P d a i K w).v t := by
  dsimp only [sample,served,probe]
  rw [show showAt P (policy (Colony.residue n d) a i K) (fun _ => pool i) z t =
    showAt P (policy (Colony.residue n d) a i K) (fun _ => pool i) w t from seen _ _ _ _ h]

theorem mean_side {v c : ℕ → ℝ} (ht : span n ≤ t)
    (hc : ∀ u, Parent n t u → |c u - 1| ≤ 2*η) :
    |mean n (fun u => c u - v u) t + mean n v t - 1| ≤ 2*η := by
  have he : mean n (fun u => c u - v u) t + mean n v t = mean n c t := by
    unfold mean;rw [sum_sub_distrib];ring
  rw [he,abs_le]
  constructor
  · linarith [le_mean (v := c) (x := 1-2*η) ht (fun u hu => by linarith [(abs_le.mp (hc _ hu)).1])]
  linarith [mean_le (v := c) (x := 1+2*η) ht (fun u hu => by linarith [(abs_le.mp (hc _ hu)).2])]

end Calendar.Island
end Competing
