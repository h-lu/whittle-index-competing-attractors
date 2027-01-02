module
public import Solutions.Calibration.Pairing

/-! The ordered-pair coefficient at each surviving age.
No expansion of the exponentially large word space is required. -/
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
namespace Pairing
variable {F} (W : F.Pairing S i r) {X : Bool → Bool → ℚ}

def factor (ε : ℚ) (a b : Bool) (j : ℕ) :=
  F.coef (1-64*ε) a r j (W.left a) * F.coef (1-64*ε) b r j (W.right b)

theorem project (h : (S.make ε θ).Admissible) (hi : ref i = true)
    (ht : (S.make ε θ).tune i = some (W.tune X)) (a b j) :
    F.moment (S.make ε θ).device i a b r j =
      -(W.factor ε a b j * X a b + W.factor ε b a j * X b a)/4 := by
  rw [moment,F.tail_second]
  let v := fun a => F.coef (1-64*ε) a r j (p := p)
  let g := fun a b k l => v a k * v b l * dir ((S.make ε θ).move i k) * W.tune X k l
  have he (k l) :
      v a k * v b l * change (S.make ε θ).device i (prodBit k l) =
        (g a b k l + g b a l k)/4 := by
    rw [tuned h hi ht]
    unfold g;ring
  change (∑ k, ∑ l, v a k * v b l * _) = _
  simp only [he,← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun k l => g b a l k)]
  have h₁ (a b) : ∑ k, ∑ l, g a b k l = -W.factor ε a b j * X a b := W.column X h a b j
  rw [h₁,h₁]
  ring

def influence (ε : ℚ) (a b : Bool) :=
  (1-64*ε) * W.factor ε a b 0 +
    ∑ k : Age p, (1-64*ε)^(k.val+2) * (1-(1-64*ε)) * W.factor ε a b (k.val+1)

theorem influence_at_zero (a b) : 0 < W.influence 0 a b := by
  simpa [influence,factor,coef] using mul_pos (W.left_pos a) (W.right_pos b)

end Pairing
end Screen
end Competing.Memory.Calibration
