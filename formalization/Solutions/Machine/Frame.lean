module
public import Solutions.Machine.Prefix

/-! The canonicality guard is a leading-bit test, with the sole
exception of the one-bit zero. Incomplete frames stay rejected. -/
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

open Tape (numeral readNat)

theorem leading_one (n : ℕ) (hn : 0 < n) : ∃ u, Tape.raw n = true::u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n;exact ⟨[],by decide⟩
    obtain ⟨u,hu⟩ := ih (n/2) (by omega) (by omega)
    rw [Tape.raw_pos hn,hu];exact ⟨_,rfl⟩

def canonical (w : Bits) := w.headD false || (w.length == 1)

theorem canonical_eq (w : Bits) :
    canonical w = true ↔ Tape.bits (numeral w) = w := by
  constructor
  · cases w with
    | nil => simp [canonical]
    | cons b w =>
      cases b
      · intro h
        have ht : w = [] := by simpa [canonical] using h
        subst w;rfl
      exact fun _ => Tape.bits_numeral _
  intro he
  rw [← he]
  generalize numeral w = n
  rcases n.eq_zero_or_pos with rfl|hn
  · rfl
  obtain ⟨u,hu⟩ := leading_one n hn
  rw [Tape.bits_pos hn,hu];rfl

def width (w : Bits) := (w.takeWhile id).length
def body (w : Bits) := (w.drop (width w+1)).take (width w)
def field (w : Bits) : Bool × ℕ × Bits :=
  ((decide (0 < width w) && decide (2*width w+1 ≤ w.length)) && canonical (body w),
    numeral (body w),w.drop (2*width w+1))

theorem field_eq (w) : readNat w = if (field w).1 then some (field w).2 else none := by
  simp only [readNat, guard, field, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq,canonical_eq,width,body]
  split_ifs <;> simp_all
  rename_i h hh
  exact hh.1.2.not_ge (h (of_decide_eq_true hh.1.1))

theorem field_drop (v) : (field v).2.2.length ≤ v.length := by simp [field]
theorem field_limit (v) : (field v).2.1 ≤ 2^v.length :=
  (value_bound _).le.trans (Nat.pow_le_pow_right (by decide) (by simp [body]))

theorem Fast.field (hw : Fast p x w) (hs : Small p (fun i => (w i).length))
    (hh : Small p (fun i => 2^(w i).length)) :
    Fast p x (fun i => Machine.field (w i)) := by
  have hk : Fast p x (fun i => width (w i)) := hw.ones hs
  have hl : Small p (fun i => width (w i)) :=
    hs.mono (fun i => (List.takeWhile_prefix _).length_le)
  have hb : Fast p x (fun i => body (w i)) :=
    (hw.takePair hk.inc hl.inc).right.take hk hl
  have ht : ∀ i, (body (w i)).length ≤ (w i).length := fun i => by simp [body]
  have hv := hb.numeral (hs.mono ht)
    (hh.mono (fun i => Nat.pow_le_pow_right (by decide) (ht i)))
  have hz := (hk.double hl).inc
  exact (((hk.pos.both (hz.le hw.len hs)).both (hb.top.either (hb.len.eq_const 1)))).pair
    (hv.pair (hw.takePair hz (hl.pack 2).inc).right)

end Competing.Calendar.Machine
