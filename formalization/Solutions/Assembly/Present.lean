module
public import Solutions.Assembly.Code

/-! Uniform selection for the compiled clock. The common set
of good physical dates tolerates any fixed bounded shift. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Assembly
open Machine
variable {I : Type} {v u p a b : ℝ}
namespace Spec
open Wire Line
variable [Fintype I] {S : Spec I} {z : S.Trace} {d t : ℕ → ℝ} {k l : ℕ}
variable {x : Analog}
open Timed

theorem display {a : Bool} {w} (hw : w = Timer.pairBit a) :
    Code.output w a = 1 ∧ Code.output w (!a) = 0 := by
  subst w
  have h := Prod.mk.inj (Timer.pair_value a)
  cases a <;> simp [Code.output,h.1,h.2,Machine.bit]

theorem Powered.certain (H : S.Powered z d t x) (ha : Accurate S)
    {a : Bool} (hl : 3*S.cycles ≤ l)
    (h : ∀ j, j ≤ l/S.cycles → l/S.cycles ≤ j+3 → view x j = Timer.pairBit a) :
    S.Seen z l a := by
  apply H.seen (by have := S.cycles_size;omega)
  intro j hj hu
  have hg : 3 ≤ l/S.cycles := (Nat.le_div_iff_mul_le S.cycles_pos).2 hl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  rw [ha,ha]
  exact display (h j (by omega) (by omega))

theorem div_close {k l D B : ℕ} (hd : 0 < D) (h : k ≤ l+B) : k/D ≤ l/D+B := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (l/D))
  have ht : k/D < l/D+B+1 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.succ_mul] at hh
    rw [Nat.succ_mul,add_mul]
    have := Nat.le_mul_of_pos_right B hd
    omega
  omega

theorem Powered.shifted (H : S.Powered z d t x) (ha : Accurate S) {B : ℕ}
    {a : Bool} (hl : 3*S.cycles ≤ l) (h₀ : l ≤ k+B) (h₁ : k ≤ l+B)
    (h : Holds S.cycles (B+3) x k a) :
    discount (k/S.cycles+B) ≤ z l (emit a) ∧ z l (emit (!a)) = 0 := by
  have hu := div_close S.cycles_pos h₀
  have hv := div_close S.cycles_pos h₁
  obtain ⟨hp,hq⟩ := H.certain ha hl (a := a) (fun j hj hg => h j (by omega) (by omega))
  exact ⟨(discount_mono hu).trans hp,hq⟩

end Spec
end Competing.Calendar.Assembly
