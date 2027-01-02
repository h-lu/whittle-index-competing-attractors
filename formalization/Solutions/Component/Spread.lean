module
public import Solutions.Component.Input

/-! The copy with the larger previous reading contributes less
to its own average. Bound the exact difference before clipping. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {i j : Fin C.n}

def NoCrossSelf (C : Circuit X) := ∀ b, C.coef b b true = 0

theorem net_diff (h : C.NoCrossSelf) (z y : Fin C.n → ℝ)
    (hi : C.group i ≠ C.inp) (he : C.group i = C.group j) :
    C.net z y i - C.net z y j =
      C.coef (C.group i) (C.group i) false * (C.feed z (C.group i) i - C.feed z (C.group i) j) := by
  have h₁ := C.cancel z y i hi
  have h₂ := C.cancel z y j (he ▸ hi)
  rw [C.receivers,C.receivers,h,Rat.cast_zero] at h₁ h₂
  rw [← he] at h₂
  linarith only [h₁,h₂]

theorem attenuate (h : C.NoCrossSelf) (z y : Fin C.n → ℝ)
    (hi : C.group i ≠ C.inp) (hf : C.group i ≠ C.fire)
    (he : C.group i = C.group j) :
    |C.net z y i - C.net z y j| ≤ |z i - z j| / 2 := by
  have h₁ := Valid.exclusion z hf
  have h₂ := Valid.exclusion z (show C.group j ≠ C.fire by rwa [← he])
  dsimp only at h₁ h₂
  rw [← he] at h₂
  let a := C.group i
  have hd : z i - z j = -((C.number a:ℝ)-1) * (C.feed z a i - C.feed z a j) := by
    unfold a;linarith only [h₁,h₂]
  have hm : 0 < (C.number a:ℝ)-1 := by
    have ht : (101:ℝ) ≤ C.number a := by exact_mod_cast Valid.more hf
    linarith
  have hl : |(C.coef a a false:ℝ)| ≤ ((C.number a:ℝ)-1)/2 := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr (C.enough a a false)
    push_cast at ht
    have hs : C.number a = C.copies := by unfold a;rw [number,ite_eq_right hi,ite_eq_right hf]
    rw [hs]
    linarith [abs_nonneg (C.coef a a false:ℝ)]
  rw [net_diff h z y hi he,abs_mul,hd,abs_mul,abs_neg,abs_of_pos hm,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)

theorem clone_row {z : Fin C.n → ℝ}
    (h : ∀ i j, C.group i = C.group j → z i = z j) : z = C.clone (C.avg z) := by
  funext i
  have he : C.avg z (C.group i) - z i = 0 := abs_nonpos_iff.mp
    (Circuit.avg_bound (x := z) (z := z i) (g := C.group i) fun j hj => by
      rw [h j i hj,sub_self,abs_zero])
  exact (sub_eq_zero.mp he).symm

end Circuit
end Competing.Calendar
