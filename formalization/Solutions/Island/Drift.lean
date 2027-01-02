module
public import Solutions.Island.Data

/-! Finite-time growth by the minimum of the previous thousand inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony Background
namespace Calendar.Island
variable {n d t s u a b j m : ℕ} {δ β η r : ℝ}

def cycles (r : ℝ) := ⌊1/r⌋₊+1
def duration (n : ℕ) (r : ℝ) := (cycles r + 1)*blockLen n

theorem enough (hr : 0 < r) : 1 < cycles r * r := by
  rw [← div_lt_iff₀ hr]
  simpa [cycles] using Nat.lt_floor_add_one (1/r)

theorem duration_cost (hr : 0 < r) (hu : r ≤ 1) :
    (duration n r:ℝ)*r ≤ 3*blockLen n := by
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 1/r))
  unfold duration cycles
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (show (⌊1/r⌋₊+1+1:ℝ)*r ≤ 3 by linarith)
    (Nat.cast_nonneg (α := ℝ) (blockLen n))]

theorem next_date (n d a : ℕ) :
    ∃ t, a ≤ t ∧ t < a+blockLen n ∧ t ≡ d [MOD period n] := by
  let L := period n
  have hh : 0 < L := length_pos n
  have h₁ := Nat.mod_lt a hh
  have h₂ := Nat.mod_lt d hh
  have h₃ := Nat.mod_add_div a L
  refine ⟨d%L+L*(a/L+1),?_,?_,?_⟩
  · rw [mul_add];omega
  · change _ < a + 1000*L
    rw [mul_add];omega
  change _ % L = d % L
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem grows (v : ℕ → ℝ) (hs : span n ≤ s)
    (hr : 0 < r) (hb : s+duration n r ≤ b)
    (hi : ∀ u, s ≤ u + blockLen n → u < s → u ≡ d [MOD period n] → 0 ≤ v u)
    (hl : ∀ t, s ≤ t → t < b → t ≡ d [MOD period n] →
      0 ≤ mean n v t → mean n v t + r ≤ v t) :
    ∃ t, s ≤ t ∧ t < b ∧ t ≡ d [MOD period n] ∧ 1 ≤ v t := by
  have hp (t) (h₁ : s ≤ t) (h₂ : t < b) (h₃ : t ≡ d [MOD period n]) :
      0 ≤ mean n v t ∧ mean n v t + r ≤ v t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      suffices 0 ≤ mean n v t from ⟨this,hl t h₁ h₂ h₃ this⟩
      refine le_mean (hs.trans h₁) fun u hu => ?_
      rcases lt_or_ge u s with h|h
      · exact hi u (h₁.trans hu.near) h (hu.same.trans h₃)
      have := ih u hu.lt h (hu.lt.trans h₂) (hu.same.trans h₃)
      linarith [this.1,this.2]
  obtain ⟨t,ht,hu,hd⟩ := next_date n d (s+cycles r*blockLen n)
  rw [duration,add_mul,one_mul,← add_assoc] at hb
  have hv := hu.trans_le hb
  refine ⟨t,by omega,hv,hd,?_⟩
  let w := fun u => if u ≡ d [MOD period n] then 1 - v u else 0
  suffices w t ≤ 0 by simpa [w,hd] using this
  refine extinct (v := w) hr (enough hr) ht ?_ ?_
  · intro u h₁ h₂
    unfold w;split
    next h₃ =>
      have := hp u h₁ (by omega) h₃
      linarith [this.1,this.2]
    exact zero_le_one
  intro u h₁ h₂ h₃ _
  have he := h₃.trans hd
  obtain ⟨k,hk,hm⟩ := exists_min_image (samples n) (fun k => v (back u k))
    (card_pos.mp (by rw [sample_count];decide))
  have hv := back_parent (hs.trans h₁) hk
  refine ⟨_,hv,?_⟩
  rw [show w u = 1-v u from ite_eq_left he,
    show w (back u k) = 1-v (back u k) from ite_eq_left (hv.same.trans he)]
  have hh : v (back u k) ≤ mean n v u := le_mean (hs.trans h₁) fun j hj => by
    obtain ⟨l,hl,rfl⟩ := parent_step hj
    exact hm _ hl
  linarith [(hp u h₁ (by omega) he).2]

end Calendar.Island
end Competing
