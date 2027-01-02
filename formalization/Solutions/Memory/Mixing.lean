module
public import Solutions.Memory.Expire

/-! The common reset gives a finite expansion by the last reset time.
It yields the exact stationary law, whose entries are rational. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing.Memory.Hardware
open Node Mass
variable {m p : ℕ} (A : Hardware m p)

def trace (f : Node m p → ℚ) (n : ℕ) :=
  ∑ k ∈ range n, A.ρ^k * A.reset (A.roll k f)

def Qtest : Module.End ℚ (Node m p → ℚ) where
  toFun := A.evolve normal
  map_add' _ _ := funext fun x => (A.step _ x).map_add _ _
  map_smul' _ _ := funext fun x => (A.step _ x).map_smul _ _

theorem Qtest_pow (n : ℕ) (f : Node m p → ℚ) : (A.Qtest ^ n) f = A.iterate n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,iterate,iterate,iterate_succ_apply'];rfl

def station : Mass (Node m p) := (atom spare).comp (A.Qtest ^ (p+2))

def πQ : QVec (size m p) := fun i => coeff A.station (num.symm i)

theorem station_apply (f) : A.station f = A.iterate (p+2) f spare := by
  rw [station,LinearMap.comp_apply,Qtest_pow];rfl

namespace Legal
variable {A} (h : A.Legal)
include h

theorem expand (n) (f : Node m p → ℚ) :
    A.iterate n f = (A.ρ^n) • A.roll n f + fun _ => A.trace f n := by
  induction n with
  | zero =>
    simp only [iterate,roll,iterate_zero_apply,pow_zero,one_smul,trace,range_zero,sum_empty]
    ext;simp
  | succ n ih =>
    ext x
    rw [iterate,iterate_succ_apply',← iterate,ih,evolve,map_add,map_smul,
      prob_const (h.step_prob ..),step_apply,Pi.add_apply,Pi.smul_apply,roll_succ]
    simp only [smul_eq_mul,trace,sum_range_succ,pow_succ]
    ring

theorem iterate_eq (f : Node m p → ℚ) (x) :
    A.iterate (p+2) f x = A.station f := by
  rw [A.station_apply,h.expand,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h.erase,h.erase]

theorem last_reset (f : Node m p → ℚ) :
    A.station f = A.ρ^(p+2) * coin m p f + A.trace f (p+2) := by
  rw [A.station_apply,h.expand,Pi.add_apply,Pi.smul_apply,h.erase];rfl

theorem equilibrium (f : Node m p → ℚ) : A.station (A.evolve normal f) = A.station f := by
  have hh : A.iterate (p+2) f = fun _ => A.station f := funext (h.iterate_eq f)
  rw [A.station_apply,iterate,← iterate_succ_apply,iterate_succ_apply',← iterate,hh,evolve,
    prob_const (h.step_prob ..)]

theorem station_prob : Mass.prob A.station := by
  have hv (n : ℕ) (f : Node m p → ℚ) (hf : ∀ x, 0 ≤ f x) (x) : 0 ≤ A.iterate n f x := by
    induction n generalizing x with
    | zero => exact hf _
    | succ n ih =>
      rw [iterate,iterate_succ_apply',evolve]
      exact (h.step_prob ..).1 _ ih
  have hu (n : ℕ) : A.iterate n (fun _ => 1) = fun _ => 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate,iterate_succ_apply',← iterate,ih]
      exact funext fun _ => h.step_total ..
  exact ⟨fun f hf => by rw [A.station_apply];exact hv _ _ hf _,by rw [A.station_apply,hu]⟩

theorem station_pos (y) : 0 < coeff A.station y := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => coeff (A.step (normal i) i) y)
    ⟨spare,mem_univ _⟩
  rw [coeff,← h.equilibrium]
  have hh := h.station_prob
  have hv := hh.1 (A.evolve normal (flag y) - fun _ => coeff (A.step (normal x) x) y)
    (fun j => sub_nonneg.mpr (hx j (mem_univ _)))
  rw [map_sub,prob_const hh] at hv
  exact (h.step_pos ..).trans_le (sub_nonneg.mp hv)

theorem ctrl_pi (i) : A.πQ (num (ctrl i)) = A.ε * A.width i := by
  rw [πQ,Equiv.symm_apply_apply,coeff,← h.equilibrium]
  have hv : A.evolve normal (flag (ctrl i)) = fun _ => A.ε * A.width i :=
    funext fun x => A.step_ctrl _ x i
  rw [hv,prob_const h.station_prob]

end Legal
end Competing.Memory.Hardware
