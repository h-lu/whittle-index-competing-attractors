module
public import Solutions.Delay.Lift

/-! The controller block is consecutive. Its tail and head sums give
the exact amounts on either side of the neutral cutoff, including for
vectors whose controller masses differ from their prescribed values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing.Memory
open Node
variable {m p : ℕ} {i j : Ctrl m}

theorem place_strict (m p : ℕ) : StrictMono (place m p) := by
  intro i j hij
  exact order key (show 3+i.val < 3+j.val from Nat.add_lt_add_left hij 3)

theorem ctrl_of_between {k : State (size m p)} (hi : place m p i ≤ k) (hj : k ≤ place m p j) :
    ∃ a, k = place m p a := by
  obtain ⟨x,rfl⟩ := num.surjective k
  have hl : 3+i.val ≤ key x := weak_order key hi
  have hu : key x ≤ 3+j.val := weak_order key hj
  cases x with
  | ctrl a => exact ⟨a,rfl⟩
  | pool u => cases u <;> simp [key] at hl hu <;> omega
  | slot a w k => have := slot_rank (m := m) a w k;omega
  | spare => rw [key] at hu;omega

theorem through_diff (x : V (size m p)) (h : i ≤ j) :
    through x (place m p j) - through x (place m p i) =
      ∑ a ∈ Ioc i j, x (place m p a) := by
  have hm := place_strict m p
  symm
  apply eq_sub_of_add_eq
  refine Eq.trans (congrArg (· + through x (place m p i)) ?_)
    (sum_sdiff (f := fun k => x k) (Iic_subset_Iic.mpr (hm.monotone h)))
  refine sum_bij (fun a _ => place m p a) ?_ (fun _ _ _ _ he => hm.injective he) ?_
    (fun _ _ => rfl)
  · intro a ha
    simp only [mem_sdiff,mem_Iic,hm.le_iff_le,not_le]
    exact (mem_Ioc.mp ha).symm
  intro b hb
  simp only [mem_sdiff,mem_Iic,not_le] at hb
  obtain ⟨a,rfl⟩ := ctrl_of_between hb.2.le hb.1
  exact ⟨a,mem_Ioc.mpr ⟨hm.lt_iff_lt.mp hb.2,hm.le_iff_le.mp hb.1⟩,rfl⟩

def clip (w z : ℝ) := min w (max z 0)

theorem clip_scale {e : ℝ} (he : 0 < e) (w z) : e * clip w z = clip (e*w) (e*z) := by
  simp only [clip,mul_min_of_nonneg _ _ he.le,mul_max_of_nonneg _ _ he.le,mul_zero]

theorem clip_split {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (z : ℝ) :
    clip w z + clip v (z-w) = clip (w+v) z := by
  simp only [clip,min_def,max_def]; split_ifs <;> linarith

theorem clip_gap {w z : ℝ} (hw : 0 ≤ w) : w - clip w z = clip w (w-z) := by
  simp only [clip,min_def,max_def]; split_ifs <;> linarith

def widths (x : V (size m p)) (i : Ctrl m) := x (place m p i)
def tail (w : Ctrl m → ℝ) (i : Ctrl m) := ∑ a ∈ Ioc i (d0 m), w a
def parts (w : Ctrl m → ℝ) (y : ℝ) (i : Ctrl m) :=
  if ref i then clip (w i) (y - tail w i)
  else clip (w i) (-y - if i = c1 m then 0 else w (c1 m))

theorem first_second (h : ¬i ≤ d0 m) : i = c1 m ∨ i = c2 m := by
  simp only [d0,c1,c2,Fin.ext_iff,Fin.le_def] at *
  omega

@[simp] theorem ref_one (m : ℕ) : ref (c1 m) = false := by simp [ref,d0,c1,Fin.le_def]
@[simp] theorem ref_two (m : ℕ) : ref (c2 m) = false := by simp [ref,d0,c2,Fin.le_def]
@[simp] theorem two_ne_one (m : ℕ) : c2 m ≠ c1 m := by simp [c1,c2,Fin.ext_iff]

theorem usage_eq (q : ℝ) {x : V (size m p)} (hx : simplex x) :
    usage q x = parts (widths x) (scan m p x - q) := by
  funext i
  unfold usage opposite parts
  split
  · rename_i hi
    have h : i ≤ d0 m := of_decide_eq_true hi
    have ht : scan m p x - through x (place m p i) = tail (widths x) i := through_diff x h
    rw [← ht,show Arm.allocation q x (place m p i) =
      clip (widths x i) (q-before x (place m p i)) from rfl,widths,clip_gap (hx.1 _)]
    congr 1
    rw [Competing.through_eq];ring
  · rename_i hi
    have h : ¬i ≤ d0 m := by simpa [ref] using hi
    change clip (widths x i) (q-before x (place m p i)) = _
    rcases first_second h with rfl|rfl
    · change clip _ (q-before x (C₁ m p)) = _
      rw [before_adj x (neighbors m p).1,ite_eq_left rfl,scan_eq]
      congr 1;ring
    · change clip _ (q-before x (C₂ m p)) = _
      rw [before_adj x (neighbors m p).2.1,Competing.through_eq,before_adj x (neighbors m p).1,
        ite_eq_right (two_ne_one m),scan_eq]
      change clip _ _ = clip _ (_ - x (C₁ m p))
      congr 1;ring

theorem parts_scale {e : ℝ} (he : 0 < e) (w : Ctrl m → ℝ) (y : ℝ) (i) :
    parts (fun j => e*w j) (e*y) i = e * parts w y i := by
  simp only [parts,tail,← mul_sum]
  split_ifs <;> rw [clip_scale he] <;> congr 1 <;> ring

theorem active_C (q : ℝ) {x : V (size m p)} (hx : simplex x) :
    usage q x (c1 m) + usage q x (c2 m) =
      clip (widths x (c1 m) + widths x (c2 m)) (q - scan m p x) := by
  rw [usage_eq q hx]
  simp only [parts,ref_one,ref_two,Bool.false_eq_true,↓reduceIte,sub_zero,neg_sub,two_ne_one]
  exact clip_split (hx.1 _) (hx.1 _) _

end Competing.Memory
