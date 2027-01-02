module
public import Solutions.Logic.Evaluate

/-! Every register has a strict negative margin under suppression.
The resulting rational signs select the locked high-price orbit. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Calendar.Logic
variable {Y : Type} [Fintype Y]

theorem mul_cap {x : ℝ} (a : ℚ) (hx : x ∈ Set.Icc (0:ℝ) 1) : a*x ≤ (|a|:ℚ) := by
  rw [Rat.cast_abs]
  exact (le_abs_self _).trans (by rw [abs_mul,abs_of_nonneg hx.1];exact mul_le_of_le_one_right (abs_nonneg _) hx.2)

theorem Program.sleep (P : Program Y) {p d t : ℝ} {z : Y → ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (i : Y) :
    P.step p d t 1 z i ≤ -5 := by
  have hh : (∑ j, (P.term i j:ℝ)*z j) ≤ (P.total i:ℝ) := by
    rw [total,Rat.cast_sum]
    exact sum_le_sum fun j _ => mul_cap _ (hz _)
  rw [step,line,damp]
  push_cast at *
  have h₁ := mul_cap (P.power i) hp
  have h₂ := mul_cap (P.event i) hd
  have h₃ := mul_cap (P.read i) ht
  rw [Rat.cast_abs] at h₁ h₂ h₃
  linarith [hp.2]

namespace Table
open Gate
variable {U : Table Y}

structure Gains (U : Table Y) : Prop where
  clock : 256 ≤ U.R
  latch : 512 ≤ U.S

omit [Fintype Y] in
theorem Gains.rate (h : U.Gains) : (256:ℝ) ≤ U.R := by exact_mod_cast h.clock
omit [Fintype Y] in
theorem Gains.lock (h : U.Gains) : (512:ℝ) ≤ U.S := by exact_mod_cast h.latch

set_option maxHeartbeats 800000 in
theorem Gains.signs (h : U.Gains) (i : Gate Y) (hi : i ≠ input) :
    if lit i then 5/4 ≤ U.eqn target 0 1 i else U.eqn target 0 1 i ≤ -1/4 := by
  have h0 : g₂ 1 = 1 := read_one (by norm_num)
  have hr := h.rate
  have hs := h.lock
  cases i
  case input => exact (hi rfl).elim
  case work j =>
    have he := U.P.sleep (p := 1) (d := 1) (t := 0) (z := fun _ => 0)
      (by simp) (by simp) (by simp) (by simp) j
    have hz : (target ∘ work : Y → ℝ) = (fun _ => 0) := by ext;simp [target,lit]
    rw [eqn,hz]
    simp [target,lit]
    linarith only [he]
  case ready i =>
    have he : target (earlier i : Gate Y) = 1 := by
      unfold earlier;split <;> simp [target,lit]
    rw [eqn,he];norm_num [lit]
  case latch b =>
    cases b <;> norm_num [eqn,target,lit,sgn,sign,delta] <;> linarith
  case time b => cases b <;> norm_num [eqn,target,lit,guardAt]
  case weightCopy b => cases b <;> norm_num [eqn,target,lit,guardAt]
  all_goals norm_num [eqn,target,lit,h0,delta,guardAt]
  linarith

theorem Gains.setting (h : U.Gains) : U.circuit.Setting lit := by
  refine ⟨U.valid,U.pure,rfl,rfl,U.comp,fun i hi => ?_⟩
  have hh := h.signs i hi
  have he := U.score_eq (i := i) hi
  change (if lit i then 5/4 ≤ U.circuit.score lit i else U.circuit.score lit i ≤ -1/4)
  split_ifs at hh ⊢
  · apply (Rat.cast_le (K := ℝ)).mp;rw [he];simpa
  apply (Rat.cast_le (K := ℝ)).mp;rw [he];simpa

end Table
end Competing.Calendar.Logic
