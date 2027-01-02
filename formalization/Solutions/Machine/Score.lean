module
public import Solutions.Machine.Compute

/-! A single cutoff for all the simulations performed at stage s.
On each fixed description it eventually exceeds the full run time.
The proof of termination is independent of any halting test. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function
namespace Competing.Calendar.Machine

variable {I J : Type} {p : Scale I} {a b : I → ℕ}
variable {X Y Z W : Type} [Reg X] [Reg Y] [Reg Z] [Reg W]
variable {x : I → X} {y : I → Y} {z : I → Z}

open Filter

def score (e s : ℕ) := s*(meter e s).1.1 / (meter e s).1.2

theorem score_le (e s) : score e s ≤ s := by
  have h := Nat.mul_le_mul_left s (meter_le e s)
  exact (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel _ (meter_pos e s))

theorem score_close {e} (he : 0 < e) (s : ℕ) :
    |(score e s:ℝ) - s*(Tape.h e s:ℝ)| ≤ 1 := by
  let a := (meter e s).1.1
  let b := (meter e s).1.2
  have hb : 0 < b := meter_pos ..
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hv : (Tape.h e s:ℝ) = (a:ℝ)/b := by
    rw [Tape.h,ite_eq_right he.ne',← meter_eq,decoded,ratio]
    push_cast;rfl
  have hs : ((score e s:ℝ))*b ≤ (s:ℝ)*a := by
    exact_mod_cast (Nat.div_mul_le_self (s*a) b)
  have ht : (s:ℝ)*a < ((score e s:ℝ)+1)*b := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (s*a/b))
  rw [hv,← mul_div_assoc,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr hs))]
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith))

theorem Fast.score {e : I → ℕ} (he : Fast p x e) (ha : Fast p x a)
    (hs : Small p a) (hw : Small p (fun i => work (a i))) (hr : ∀ i, Ready (e i) (p i)) :
    Fast p x (fun i => Machine.score (e i) (a i)) := by
  have ht := he.meter ha hs hw hr
  have hb : Small p (fun i => (Machine.meter (e i) (a i)).1.2) := hw.mono fun _ => meter_bound ..
  have hc := hb.mono (b := fun i => (Machine.meter (e i) (a i)).1.1) fun _ => meter_le ..
  exact (ha.mul ht.left.left hs hc).div ht.left.right (hs.mul hc) hb (fun _ => meter_pos ..)

def allowance (s : ℕ) := (s+2)^(s+1)
theorem work_le (s) : work s ≤ allowance s :=
  Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem budget_le (s) : s+2 ≤ allowance s :=
  Nat.le_self_pow (by omega) _
def Test := {z : ℕ × ℕ // Ready z.1 (allowance z.2)}
def testScale : Scale Test := ⟨fun z => allowance z.1.2,fun z => by
  have := budget_le z.1.2;omega⟩

theorem compile_score : ∃ (D : Device (ℕ × ℕ) ℕ) (k : ℕ),
    ∀ e s, Ready e (allowance s) → D.Result (e,s) (allowance s ^ k) (score e s) := by
  have hs : Small testScale (fun z => z.1.2) :=
    testScale.small.mono (fun z => (Nat.le_add_right ..).trans (budget_le z.1.2))
  have hw : Small testScale (fun z => work z.1.2) := testScale.small.mono fun _ => work_le _
  obtain ⟨D,k,hk⟩ := Fast.score (x := fun z : Test => z.val) Fast.fst Fast.snd hs hw
    (fun z => z.property)
  exact ⟨D,k,fun e s h => hk ⟨(e,s),h⟩⟩

def counter := compile_score.choose
def exponent := compile_score.choose_spec.choose
def countOnes (e s) := counter.out (counter.atTime (e,s) (allowance s ^ exponent))

theorem count_late (e) : ∀ᶠ s in atTop, countOnes e s = score e s := by
  obtain ⟨k,hk⟩ := ready_late e
  filter_upwards [eventually_ge_atTop k] with s hs
  exact (compile_score.choose_spec.choose_spec e s (hk _ (by have := budget_le s;omega))).2

end Competing.Calendar.Machine
