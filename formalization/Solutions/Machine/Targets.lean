module
public import Solutions.Machine.Packet

/-! Index the served target by advancing through frames. A failure
discards the malformed suffix and all later lookups fail. -/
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


def skip (w : Bits) (n : ℕ) := (fun v => (packet v).2)^[n] w

theorem skip_bound (v : Bits) (n) : (skip v n).length ≤ v.length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [skip,iterate_succ_apply']
    exact (packet_drop _).trans ih

theorem packet_nil : packet [] = ((0,0),[]) := rfl
theorem skip_nil (k) : skip [] k = [] := iterate_fixed (f := fun v => (packet v).2) rfl k

def target (w : Bits) (j : ℕ) : Fraction :=
  if j < w.length then (packet (skip w j)).1 else (0,0)

def value (f : Fraction) : Option ℚ := if 0 < f.2 then some (ratio f) else none

theorem parse_index (w : Bits) (n j : ℕ) :
    (Tape.parse n w)[j]? = if j < n then value (packet (skip w j)).1 else none := by
  induction n generalizing w j with
  | zero => simp [Tape.parse]
  | succ n ih =>
    rw [Tape.parse,packet_read]
    by_cases h : 0 < (packet w).1.2
    · rw [ite_eq_left h]
      cases j with
      | zero =>
        rw [ite_eq_left (Nat.succ_pos _)]
        change some _ = value (packet w).1
        rw [value,ite_eq_left h]
      | succ j =>
        simp only [List.getElem?_cons_succ,ih,Nat.succ_lt_succ_iff]
        rw [skip,skip,iterate_succ_apply]
    rw [ite_eq_right h]
    cases j with
    | zero =>
      rw [ite_eq_left (Nat.succ_pos _)]
      change none = value (packet w).1
      rw [value,ite_eq_right h]
    | succ j =>
      have hz : skip w (j+1) = [] := by
        rw [skip,iterate_succ_apply,packet_failure w h]
        exact skip_nil _
      simp [hz,packet_nil,value]

theorem target_eq (w : Bits) (j) :
    (Tape.parse w.length w)[j]? = value (target w j) := by
  rw [parse_index,target];split <;> rfl

theorem target_bound (w : Bits) (j) :
    (target w j).1 ≤ (target w j).2 ∧ (target w j).2 ≤ 2^w.length := by
  rw [target];split
  · have hh := packet_bound (skip w j)
    exact ⟨hh.1,hh.2.trans (Nat.pow_le_pow_right (by decide) (skip_bound _ _))⟩
  exact ⟨le_rfl,Nat.zero_le _⟩

namespace Fast
theorem skip (hw : Fast p x w) (hs : Small p (fun i => (w i).length))
    (hh : Small p (fun i => 2^(w i).length)) (ha : Fast p x a) (hu : Small p a) :
    Fast p x (fun i => Machine.skip (w i) (a i)) := by
  refine repeatSteps (fun i j => Machine.skip (w i) j) ha hu hw ?_
  have hs' := hs.outer (b := a)
  have hh' := hh.outer (b := a)
  refine (previous.packet (hs'.mono (fun u => skip_bound _ u.k))
    (hh'.mono (fun u => Nat.pow_le_pow_right (by decide) (skip_bound _ u.k)))).right.congr
    (fun u => ?_)
  unfold Machine.skip
  rw [iterate_succ_apply']

theorem target (hw : Fast p x w) (hs : Small p (fun i => (w i).length))
    (hh : Small p (fun i => 2^(w i).length)) (ha : Fast p x a) (hu : Small p a) :
    Fast p x (fun i => Machine.target (w i) (a i)) := by
  have ht := (hw.skip hs hh ha hu).packet (hs.mono (fun _ => skip_bound ..))
    (hh.mono (fun _ => Nat.pow_le_pow_right (by decide) (skip_bound ..)))
  simpa [Machine.target] using (ha.lt hw.len hs).branch ht.left ((nat 0).pair (nat 0))

end Fast
end Competing.Calendar.Machine
