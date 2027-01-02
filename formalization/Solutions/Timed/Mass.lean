module
public import Solutions.Timed.View

/-! Lower bounds uniform in both endpoints. A run of complete
periods loses at most two boundary periods under arbitrary cuts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

def mass (w : ℕ → ℝ) (i j) := ∑ t ∈ Ico i j, w t

theorem mass_split (w : ℕ → ℝ) (h : i ≤ j) (g : j ≤ k) :
    mass w i j + mass w j k = mass w i k := sum_Ico_consecutive w h g

theorem mass_nonneg (hw : ∀ t, 0 ≤ w t) (i j) : 0 ≤ mass w i j :=
  sum_nonneg fun t _ => hw t

theorem mass_mono (hw : ∀ t, 0 ≤ w t) (h : i ≤ j) (g : k ≤ l) :
    mass w j k ≤ mass w i l := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h g)
      fun t _ _ => hw t

theorem mass_floor (h : ∀ t, i ≤ t → t < j → p ≤ w t) (hij : i ≤ j) :
    ((j:ℝ)-i)*p ≤ mass w i j := by
  have he := sum_le_sum (s := Ico i j) (f := fun _ => p) (g := w)
    (fun t ht => h t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hij] at he
  exact he

theorem together (h : ((j:ℝ)-i)*p ≤ mass w i j+E)
    (g : ((k:ℝ)-j)*p ≤ mass w j k+F) (hi : i ≤ j) (hj : j ≤ k) :
    ((k:ℝ)-i)*p ≤ mass w i k + (E+F) := by
  rw [← mass_split _ hi hj]
  linarith

structure Covers (w : ℕ → ℝ) (p E : ℝ) (n a b : ℕ) : Prop where
  nonneg : 0 ≤ E
  lower : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b → j ≤ n →
    ((j:ℝ)-i)*p ≤ mass w i j + E

theorem Covers.weaken (h : Covers w p E n a b) (he : E ≤ F) : Covers w p F n a b :=
  ⟨h.nonneg.trans he,fun i j hi hj hb hn => (h.lower i j hi hj hb hn).trans
    (add_le_add_right he _)⟩

theorem Covers.join (h : Covers w p E n a b) (g : Covers w p F n b c) :
    Covers w p (E+F) n a c := by
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  intro i j hi hj hc hn
  rcases le_total j b with hb|hb
  · exact (h.weaken (le_add_of_nonneg_right g.nonneg)).lower i j hi hj hb hn
  rcases le_total b i with hbi|hbi
  · exact (g.weaken (le_add_of_nonneg_left h.nonneg)).lower i j hbi hj hc hn
  exact together (h.lower i b hi hbi le_rfl (hb.trans hn)) (g.lower b j le_rfl hb hc hn) hbi hb

theorem drop (hw : ∀ t, 0 ≤ w t) (hp : p ≤ 1) (hi : i ≤ j) (hj : j ≤ i+m) :
    ((j:ℝ)-i)*p ≤ mass w i j + m := by
  have hi' : (i:ℝ) ≤ j := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ i+m := by exact_mod_cast hj
  nlinarith [mass_nonneg hw i j]

theorem empty_cover (hw : ∀ t, 0 ≤ w t) (hp : p ≤ 1) (hb : b ≤ a+m) :
    Covers w p m n a b := by
  refine ⟨by positivity,fun i j hi hj hc _ => drop hw hp hj (by omega)⟩

def Blocks (w : ℕ → ℝ) (p : ℝ) (a d r : ℕ) :=
  ∀ k < r, (d:ℝ)*p ≤ mass w (a+k*d) (a+(k+1)*d)

theorem Blocks.through (h : Blocks w p a d r) (hw : ∀ t, 0 ≤ w t) (hp : p ≤ 1)
    (hi : a ≤ i) (hj : i ≤ a+r*d) :
    ((↑(a+r*d):ℝ)-i)*p ≤ mass w i (a+r*d) + d := by
  induction r with
  | zero => exact drop hw hp hj (by simp;omega)
  | succ r ih =>
    have he : a+(r+1)*d = a+r*d+d := by rw [Nat.succ_mul,add_assoc]
    rcases le_total i (a+r*d) with hb|hb
    · have ht := ih (fun k hk => h k (by omega)) hb
      have hu := h r (Nat.lt_succ_self _)
      rw [← mass_split w hb (show a+r*d ≤ a+(r+1)*d by omega),he]
      rw [he] at hu
      rw [Nat.cast_add]
      linarith
    exact drop hw hp hj (by omega)

theorem Blocks.covers (h : Blocks w p a d r) (hw : ∀ t, 0 ≤ w t) (hp : p ≤ 1) (n) :
    Covers w p ((d:ℝ)+d) n a (a+r*d) := by
  induction r with
  | zero =>
    apply (empty_cover (n := n) (m := d) hw hp (by simp)).weaken
    exact le_add_of_nonneg_right (by positivity)
  | succ r ih =>
    refine ⟨by positivity,?_⟩
    intro i j hi hj hb hn
    have h' : Blocks w p a d r := fun k hk => h k (by omega)
    have he : a+(r+1)*d = a+r*d+d := by rw [Nat.succ_mul,add_assoc]
    rcases le_total j (a+r*d) with hc|hc
    · exact (ih h').lower i j hi hj hc hn
    rcases le_total i (a+r*d) with ha|ha
    · exact together (h'.through hw hp hi ha) (drop hw hp hc (by omega)) ha hc
    have ht := drop (m := d) hw hp hj (by omega)
    linarith

end Competing.Calendar.Machine.Timed
