module
public import Solutions.Timed.Mass

/-! Trimming a constant margin from both sides of a run of equal
symbols protects every permitted phase and displacement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace Competing.Calendar.Machine.Timed
variable {w : ℕ → ℝ} {i j k l a b c m n d r s t K B : ℕ} {p q ε E F : ℝ}

def Holds (d K : ℕ) (v : Analog) (t : ℕ) (a : Bool) :=
  ∀ j, j ≤ t/d+K → t/d ≤ j+K → view v j = Timer.pairBit a

theorem holds_disjoint {v t} {a : Bool} (h : Holds d K v t a) (g : Holds d K v t (!a)) :
    False := by
  have he := (h (t/d) (by omega) (by omega)).symm.trans (g _ (by omega) (by omega))
  have hh := Timer.pair_value a
  rw [he,Timer.pair_value] at hh
  cases a <;> norm_num [bit] at hh

theorem interior (hw : ∀ t, 0 ≤ w t) (ha : a*d ≤ i) (hb : j ≤ b*d)
    (h : ∀ t, i ≤ t → t < j → 1 ≤ w t) :
    (j:ℝ)-i ≤ mass w (a*d) (b*d) := by
  rcases le_total i j with ht|ht
  · have := (mass_floor h ht).trans (mass_mono hw ha hb)
    simpa using this
  exact (sub_nonpos.mpr (by exact_mod_cast ht)).trans (mass_nonneg hw ..)

def Window (d K : ℕ) (s j : ℕ) (a b : ℕ) (t : ℕ) :=
  (day s j a + K)*d ≤ t ∧ t+K*d < day s j (a+b)*d

theorem window_holds (hd : 0 < d) (hs : 0 < s) (h : Window d K s j a b t)
    {v y} (hv : ∀ i, a ≤ i → i < a+b → ∀ k < weight s, view v (day s j i+k) = y)
    {l} (hl : l ≤ t/d+K) (hu : t/d ≤ l+K) : view v l = y := by
  have h₁ := (Nat.le_div_iff_mul_le hd).mpr h.1
  have h₂ : t/d+K < day s j (a+b) := by
    by_contra! ht
    have hf := (Nat.mul_le_mul_right d ht)
    rw [add_mul] at hf
    have := Nat.div_mul_le_self t d
    have := h.2
    omega
  have hw : 0 < weight s := Nat.mul_pos hs (factor_pos s)
  have h₃ : l-day s j a < b*weight s := by
    have he : day s j (a+b) = day s j a + b*weight s := by unfold day;ring
    omega
  obtain ⟨i,k,hi,hk,he⟩ := div_split hw h₃
  have hj : l = day s j (a+i) + k := by
    have ht : day s j (a+i) = day s j a + i*weight s := by unfold day;ring
    omega
  rw [hj]
  exact hv _ (by omega) (by omega) k hk

def beginWord (s j : ℕ) := onset s + Timer.overhead s + j*period s

theorem trimmed (hw : ∀ t, 0 ≤ w t) (hab : a+b ≤ s+2)
    (h : ∀ t, Window d K s j a b t → 1 ≤ w t) :
    (b:ℝ)*weight s*d-2*K*d ≤ mass w (beginWord s j*d) (beginWord s (j+1)*d) := by
  let l := (day s j a + K)*d
  let u := day s j (a+b)*d-K*d
  have ha : beginWord s j*d ≤ l := Nat.mul_le_mul_right _ (by unfold day beginWord;omega)
  have hb : u ≤ beginWord s (j+1)*d := by
    apply le_trans (Nat.sub_le _ _)
    apply Nat.mul_le_mul_right
    unfold day beginWord
    rw [Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
  have ht := interior hw ha hb (fun t hi hj => h t ⟨hi,by unfold u at hj;omega⟩)
  apply le_trans _ ht
  have hg : (day s j (a+b):ℝ)*d ≤ (u:ℝ)+K*d := by
    exact_mod_cast (show day s j (a+b)*d ≤ u+K*d by unfold u;omega)
  have he : day s j (a+b) = day s j a + b*weight s := by unfold day;ring
  rw [he] at hg
  unfold l
  push_cast at *
  linarith

end Competing.Calendar.Machine.Timed
