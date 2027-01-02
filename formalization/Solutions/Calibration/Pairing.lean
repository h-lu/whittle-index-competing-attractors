module
public import Solutions.Calibration.Balance

/-! Two separate lags for each of the two positive channels.
An ordered tilt table realizes all symmetric corrections,
with two ordered terms contributing to a mixed entry. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Calibration
open Node Mass Birth
variable {m p : ℕ} {i : Ctrl m} {k l : Age p} {A : Hardware m p} {P : Plan m p}
namespace Screen
variable (F : Screen m) {r j : ℕ} {a b : Bool} {q : ℚ}
variable {S : Table m p} {ε : ℚ} {θ : Ctrl m → Tilt p}

structure Pairing (S : Table m p) (i : Ctrl m) (r : ℕ) where
  left : Bool → Age p
  right : Bool → Age p
  separate : ∀ a b, left a ≠ right b
  send : ∀ k ∈ Set.range left ∪ Set.range right, S.line i k < 0
  left_pos : ∀ a, 0 < F.bit a (r+((left a).val+1))
  right_pos : ∀ a, 0 < F.bit a (r+((right a).val+1))
  left_zero : ∀ a b, a ≠ b → F.bit a (r+((left b).val+1)) = 0
  right_zero : ∀ a b, a ≠ b → F.bit a (r+((right b).val+1)) = 0

namespace Pairing
variable {F} (W : F.Pairing S i r)

def tune (X : Bool → Bool → ℚ) : Tilt p := fun k l =>
  ∑ a, ∑ b, if k = W.left a then (if l = W.right b then X a b else 0) else 0

theorem diagonal (X k) : W.tune X k k = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split
  next he => rw [he,ite_eq_right (W.separate a b)]
  rfl

theorem off (X) (hk : ¬ k ∈ Set.range W.left) (l) : W.tune X k l = 0 := by
  have he (a) : k ≠ W.left a := fun h => hk ⟨a,h.symm⟩
  simp [tune,he]

theorem left_neg (a) : S.line i (W.left a) < 0 := W.send _ (Or.inl ⟨a,rfl⟩)

theorem inner (X : Bool → Bool → ℚ) (f : Age p → Age p → ℚ) :
    ∑ k, ∑ l, f k l * W.tune X k l = ∑ a, ∑ b, f (W.left a) (W.right b)*X a b := by
  simp only [tune,mul_sum]
  calc
    _ = ∑ k, ∑ a, ∑ b, ∑ l, f k l *
        (if k = W.left a then (if l = W.right b then X a b else 0) else 0) := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single (W.left a) _ (by simp),sum_eq_single (W.right b) _ (by simp)]
      · simp
      · intro l _ hl;simp [hl]
      intro k _ hk;simp [hk]

theorem column (X : Bool → Bool → ℚ) (h : (S.make ε θ).Admissible) (a b j) :
    (∑ k, ∑ l, F.coef (1-64*ε) a r j k * F.coef (1-64*ε) b r j l *
      dir ((S.make ε θ).move i k) * W.tune X k l) =
    -(F.coef (1-64*ε) a r j (W.left a) * F.coef (1-64*ε) b r j (W.right b)) * X a b := by
  rw [W.inner X (fun k l => F.coef (1-64*ε) a r j k * F.coef (1-64*ε) b r j l *
    dir ((S.make ε θ).move i k))]
  rw [sum_eq_single a _ (by simp),sum_eq_single b _ (by simp)]
  · have h₁ : (S.make ε θ).move i (W.left a) < 0 :=
      div_neg_of_neg_of_pos (W.left_neg a) (pow_pos h.survive _)
    rw [dir,ite_eq_left h₁];ring
  · intro c _ hc;simp [coef,W.right_zero _ _ (Ne.symm hc)]
  intro c _ hc;simp [coef,W.left_zero _ _ (Ne.symm hc)]

end Pairing
end Screen
end Competing.Memory.Calibration
