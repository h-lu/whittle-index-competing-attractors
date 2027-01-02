module
public import Solutions.Basin.Config

/-! A date with a periodic prehistory. The extra active command
at that date has the same exact contribution to both markers and
all their slots. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Calendar.Kick
variable {n t : ℕ} {k : Step n} {B : Board n}

def date (n) := pulse n + 2*span n
def edge (n) := date n + span n

theorem enough (n) : memory n+2 ≤ date n := settled n (pulse n)
theorem before (n) : span n ≤ date n := by rw [span_eq];have := enough n;omega
theorem phase (n) : date n ≡ pulse n [MOD period n] := later₂ ..
theorem blank (n) (j : Label n) : ¬ date n ≡ slot j [MOD half n] := by
  intro he
  apply pulse_avoids n 0 j
  rw [slot_zero,zero_add]
  exact (shrink (phase _)).symm.trans he

def insert (n : ℕ) (v : ℕ → ℝ) (t : ℕ) := if t = date n then (1:ℝ)/5 else v t

def bonus (B : Board n) (t : ℕ) :=
  ∑ k : Step n, if back t k = date n then B.φ k (1/5) else 0

theorem old {v} (ht : edge n < t) (k : Step n) : insert n v (back t k) = v (back t k) := by
  unfold edge at ht
  have hh := back_bounds t k (by omega)
  exact ite_eq_right (by omega)

theorem late (B : Board n) (ht : edge n < t) : bonus B t = 0 := by
  unfold edge at ht
  refine sum_eq_zero fun k _ => ite_eq_right ?_
  have := back_bounds t k (by omega)
  omega

theorem forced (B : Board n) (ht : date n < t) (hu : t ≤ edge n) :
    ∃ k : Step n, back t k = date n ∧ bonus B t = B.φ k (1/5) := by
  unfold edge at hu
  rw [span_eq] at hu
  let k : Step n := ⟨t-date n-1,by omega⟩
  have hh : back t k = date n := by change t-(t-date n-1+1) = _;omega
  refine ⟨k,hh,?_⟩
  rw [bonus,sum_eq_single k,ite_eq_left hh]
  · intro l _ hl
    refine ite_eq_right fun he => hl (ticks_inj _ ?_)
    have hv : span n ≤ t := (before n).trans ht.le
    have h₁ := (back_bounds t k hv).2.2
    have h₂ := (back_bounds t l hv).2.2
    omega
  simp

theorem extra (B : Board n) (ht : date n < t) (hu : t ≤ edge n) {j : Label n}
    (he : t ≡ slot j [MOD half n]) : bonus B t = 1/2500 := by
  obtain ⟨k,hk,hv⟩ := forced B ht hu
  have hh : mode n (residue k) = .other := by
    refine (other_iff (Nat.mod_lt _ (length_pos _))).mpr ?_
    intro i hi
    have hs : ticks k ≡ slot i [MOD half n] := (shrink (Nat.mod_modEq _ (period n))).symm.trans hi
    have hd := (back_bounds t k ((before n).trans ht.le)).2.2
    rw [hk,add_comm] at hd
    apply pulse_avoids n i j
    have := hs.symm.add (shrink (phase n)).symm
    rw [hd] at this
    exact this.trans he
  rw [hv,B.c_blank hh,read_of_mem (by constructor <;> norm_num)]
  norm_num

theorem small (h : B.Valid) (ht : date n < t) : |bonus B t| ≤ 1/20 := by
  rcases le_or_gt t (edge n) with hu|hu
  · obtain ⟨k,_,he⟩ := forced B ht hu
    have hh := (Rat.cast_le (K := ℝ)).mpr (h.small.bound true k)
    push_cast at hh
    rw [he,Board.φ]
    norm_num [Memory.clip,abs_mul]
    linarith
  rw [late B hu,abs_zero];norm_num

theorem nonneg (B : Board n) (ht : date n < t) {j : Label n}
    (he : t ≡ slot j [MOD half n]) : 0 ≤ bonus B t := by
  rcases le_or_gt t (edge n) with hu|hu
  · rw [extra B ht hu he];norm_num
  rw [late B hu]

end Competing.Calendar.Kick
