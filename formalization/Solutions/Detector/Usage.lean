module
public import Solutions.Detector.Periodic

/-! The actual responsive D masses on an exact marker orbit are
the mask times ελ. Both C controllers are active just at the marker. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar
open Memory Memory.Calibration
variable {n : ℕ} {r : ℕ}
variable {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {β : ℝ} {x : Fin n → ℝ}
  {v : Fin n → ℚ} {G : Screen (2*n)} {A : Hardware (2*n) (memory n)}

def marked (v : Fin n → ℚ) (t : ℕ) (i) :=
  match findSlot n (t % period n) with
  | none => 0
  | some j => if i = j then v i else if j < i then 1 else 0

def payment (B : Board n) (ε : ℚ) (v : Fin n → ℚ) (t : ℕ) (i : Pos n) :=
  if ref i then ((chooseGate i).elim 0 fun j => ε*B.lam*marked v t j)
  else if t ≡ 0 [MOD period n] then ε*B.width i else 0

def Compatible (G : Screen (2*n)) (A : Hardware (2*n) (memory n))
    (x : Fin n → ℝ) (v : Fin n → ℚ) :=
  ∀ i, x i ≠ v i → ∀ a b, G.gradient A (gate i) a b (stamp i) = 0

theorem marked_at {t j} (h : mask x t j ≠ (marked v t j:ℝ)) :
    t ≡ stamp j [MOD period n] ∧ x j ≠ (v j:ℝ) := by
  unfold mask marked at h
  cases he : findSlot n (t%period n) with
  | none => simp [he] at h
  | some i =>
    have ht := find_iff.mp he
    by_cases hi : j = i
    · subst i
      exact ⟨by rw [Nat.ModEq,stamp,ht,Nat.mod_mod],by simpa [he] using h⟩
    simp [hi,he,apply_ite Rat.cast] at h

theorem usage_gate (h : Pattern P w δ β x) (ε θ t j) :
    let A := (P.board w δ).apparatus ε θ
    A.feed ((P.board w δ).wave β x) t (gate j) = (ε:ℝ)*w*mask x t j := by
  let B := P.board w δ
  have hh : B.z j (B.wave β x t) = mask x t j := congrFun (congrFun h.gates t) j
  change (ε:ℝ)*(if ref (gate j) then parts B.w (B.wave β x t) (gate j) else _) = _
  rw [gate_ref,ite_eq_left rfl,parts,gate_ref,ite_eq_left rfl,← h.okay.weighted,hh,mul_assoc]
  rfl

theorem usage_C (h : Pattern P w δ β x) (t)
    {i} (hi : ref i = false) :
    ((P.board w δ).apparatus ε θ).feed ((P.board w δ).wave β x) t i =
    (payment (P.board w δ) ε v t i:ℝ) := by
  have hh : clip 1 (- (P.board w δ).wave β x t) = full n t := h.active t
  let B := P.board w δ
  simp only [Hardware.feed,Hardware.command,Hardware.inputs,hi,Bool.false_eq_true,ite_false,
    hh,parts,neg_neg,payment,full]
  change (ε:ℝ)*clip (B.width i) (_ - if i = c1 _ then 0 else (B.width _ : ℝ)) = _
  rcases ref_iff.mp hi with rfl|rfl <;>
    split_ifs <;> simp [B,two_ne_one,clip,Board.width₁,Board.width₂] at * <;> norm_num

end Competing.Calendar
