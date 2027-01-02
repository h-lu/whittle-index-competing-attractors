module
public import Solutions.Machine.Frame

/-! Extract a target with its original, possibly unreduced,
numerator and denominator. Denominator zero signals failure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}
open Competing.Tape (Bits)
variable {w : I → Bits}


abbrev Fraction := ℕ × ℕ
def ratio (z : Fraction) : ℚ := z.1 / (z.2:ℚ)
def packet (w : Bits) : Fraction × Bits :=
  let h := field w
  let g := field h.2.2
  if h.1 && g.1 && decide (0 < g.2.1) && decide (h.2.1 ≤ g.2.1)
    then ((h.2.1,g.2.1),g.2.2) else ((0,0),[])

def fetch (w : Bits) : Option ℚ :=
  if 0 < (packet w).1.2 then some (ratio (packet w).1) else none

theorem packet_read (w : Bits) :
    Tape.readTarget w = if 0 < (packet w).1.2 then
      some (ratio (packet w).1,(packet w).2) else none := by
  unfold Tape.readTarget
  rw [field_eq]
  by_cases h : (field w).1 = true
  · rw [ite_eq_left h]
    simp
    rw [field_eq]
    by_cases g : (field (field w).2.2).1 = true
    · rw [ite_eq_left g]
      simp
      simp only [packet,h,g,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,guard,ratio]
      split_ifs <;> simp_all
    simp [packet,h,g]
  simp [packet,h]

theorem packet_drop (w) : (packet w).2.length ≤ w.length := by
  unfold packet
  dsimp only
  split
  · exact (field_drop _).trans (field_drop _)
  exact Nat.zero_le _

theorem packet_bound (w) :
    (packet w).1.1 ≤ (packet w).1.2 ∧ (packet w).1.2 ≤ 2^w.length := by
  unfold packet
  dsimp only
  split
  next h =>
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact ⟨he,(field_limit _).trans (Nat.pow_le_pow_right (by decide) (field_drop _))⟩
  exact ⟨le_rfl,Nat.zero_le _⟩

theorem packet_failure (w) (h : ¬0 < (packet w).1.2) : (packet w).2 = [] := by
  unfold packet at h ⊢
  dsimp only at h ⊢
  split
  next hg =>
    rw [ite_eq_left hg] at h
    exact (h (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).2)).elim
  rfl

theorem Fast.packet (hw : Fast p x w) (hs : Small p (fun i => (w i).length))
    (hh : Small p (fun i => 2^(w i).length)) :
    Fast p x (fun i => Machine.packet (w i)) := by
  have h := hw.field hs hh
  have hu := hh.mono (b := fun i => 2^(Machine.field (w i)).2.2.length)
    (fun i => Nat.pow_le_pow_right (by decide) (field_drop _))
  have g := h.right.right.field (hs.mono fun _ => field_drop _) hu
  have hb := g.right.left
  exact ((((h.left.both g.left).both hb.pos).both
    (h.right.left.le hb (hu.mono fun _ => field_limit _)))).branch
    ((h.right.left.pair hb).pair g.right.right) (((nat 0).pair (nat 0)).pair nil)

end Competing.Calendar.Machine
