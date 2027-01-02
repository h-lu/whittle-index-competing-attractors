module
public import Solutions.Background.Window

/-! Trace any discrepancy in an observed bit to an earlier action at
the same reset label. Only the last reservoir coin is relevant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
namespace Background
variable {m p N K t u : ℕ} {P : Plan m p}


def report (b : Bool) : Node m p → ℕ → Bool
  | x, 0 => above x
  | slot _ w j, k+1 =>
      if h : j.val+(k+1) < p+1 then w ⟨j.val+(k+1),h⟩ else b
  | _, _+1 => b

@[simp] theorem current (b : Bool) (x : Node m p) : report b x 0 = above x := rfl

theorem expire (x : Node m p) (b : Bool) : report b x (p+1) = b := by
  cases x with
  | slot _ _ j => rw [report,dite_eq_right (by omega)]
  | _ => rfl

def old (x : Node m p) := x ≠ spare ∧ ∀ i, x ≠ ctrl i

theorem carry (P : Plan m p) {b : Bool} (e : Draw m p) {x : Node m p} (hx : old x)
    (a : Bool) (k) (hk : k = 0 → e.2 = b) :
    report b (fresh P e a x) k = report b x (k+1) := by
  cases x with
  | ctrl i => exact (hx.2 i rfl).elim
  | spare => exact (hx.1 rfl).elim
  | pool c => cases k;exact hk rfl;rfl
  | slot r w j =>
    rw [fresh]
    split
    next hj =>
      cases k with
      | zero => simp [report,above,show j.val+1 < p+1 by omega]
      | succ k =>
        simp only [report]
        split_ifs <;> try omega
        · congr 2;omega
        rfl
    next hj =>
      cases k with
      | zero => simp [report,above,show ¬j.val+1 < p+1 by omega,hk]
      | succ k => simp [report,show ¬j.val+(k+1+1) < p+1 by omega]

theorem born (P : Plan m p) (e : Draw m p) (b : Bool) (i : Ctrl m) (a : Bool) (k : Age p) :
    report b (fresh P e a (ctrl i)) k.val = issue P e i a k := by
  rcases k with ⟨_|k,hk⟩
  · rfl
  simp only [fresh,report,Fin.val_zero,Nat.zero_add,dite_eq_left hk]

theorem extra (P : Plan m p) (e : Draw m p) (z : Node m p) (a) :
    tick P e a z = spare ↔ e.1.dest = some spare := by
  unfold tick
  cases e.1.dest <;> simp only [Option.getD,Option.some.injEq,reduceCtorEq]
  cases z <;> simp [fresh];split <;> simp

end Background
end Competing
