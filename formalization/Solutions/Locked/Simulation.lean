module
public import Solutions.Locked.Pattern

/-! Realizability of a prescribed scalar history in the simplex.
During the auxiliary simulation only, choose the cutoff at each
date to give the prescribed reading. Each allocation is a prefix
in [0,1] on every arm. After the memory expires the state is the
lift of the history and no longer depends on the simulation start. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace Competing.Memory.Hardware
variable {m p t : ℕ} {A : Hardware m p}

def feed (A : Hardware m p) (z : ℕ → ℝ) (t : ℕ) :=
  A.command (z t) (clip 1 (-z t))

def sim (A : Hardware m p) (z : ℕ → ℝ) : ℕ → V (size m p) :=
  Nat.rec A.π fun s x => (A.arm 0).real.fluid (scan m p x - (A.ε:ℝ)*z s) x

theorem sim_step (A : Hardware m p) (z t) : A.sim z (t+1) =
    (A.arm 0).real.fluid (scan m p (A.sim z t) - (A.ε:ℝ)*z t) (A.sim z t) := rfl

namespace Legal
variable (h : A.Legal) (z : ℕ → ℝ)
include h

theorem low_mass {x : V (size m p)} (hx : Competing.simplex x) (v q) :
    2*(A.ε:ℝ) ≤ (A.arm v).real.fluid q x (low m p) := by
  rw [Arm.fluid_apply]
  calc
    _ = ∑ i, x i * (2*(A.ε:ℝ)) := by rw [← sum_mul,← mass,hx.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
      simp only [Fintype.sum_bool,Support.priority_true,Support.priority_false]
      have hl := Arm.allocation_nonneg hx q i
      have hu := sub_nonneg.mpr (Arm.allocation_le q x i)
      linarith [mul_le_mul_of_nonneg_left (h.low_row v i true) hl,
        mul_le_mul_of_nonneg_left (h.low_row v i false) hu]

theorem simulation (t) : Competing.simplex (A.sim z t) ∧ A.Preset (A.sim z t) := by
  induction t with
  | zero => exact ⟨h.simplex,h.ctrl_real⟩
  | succ t ih =>
    rw [sim_step]
    exact ⟨Arm.fluid_simplex (h.stochastic _) _ ih.1,A.preset_fluid _ _ ih.1 _⟩

theorem sim_low (ht : 0 < t) : 2*(A.ε:ℝ) ≤ A.sim z t (low m p) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [sim_step];exact h.low_mass (h.simulation z _).1 _ _

theorem sent (t) :
    A.sim z (t+1) = h.Q.forward (A.sim z t) + A.impact 0 (A.feed z t) := by
  obtain ⟨hx,hp⟩ := h.simulation z t
  rw [sim_step,h.regular_mean _ hx hp,y,sub_sub_cancel,mul_div_cancel_left₀ _ h.eps_real.ne']
  rfl

theorem sim_formula (ht : p+2 ≤ t) : A.sim z t = A.π + A.history (A.feed z) t :=
  h.clean ht (h.simulation z _).1 (fun _ _ _ => h.sent z _)

theorem sim_reading {b : Age p → ℚ} (hb : A.Balanced b) (q : ℝ) (ht : p+2 ≤ t) :
    A.y q (A.sim z t) = (A.offset b:ℝ) - A.β q +
      A.delayed (fun s => clip 1 (-z s)) z t := by
  have hv := h.clean_read (x := A.sim z) (a := A.feed z) ht
    (h.simulation z _).1 (fun _ _ _ => h.sent z _) hb
  simp only [echo,feed,command_read,← mul_sum] at hv
  rw [y,hv,β,delayed]
  field_simp [h.eps_real.ne']
  ring

theorem follows_sim (q : ℝ) (v) (he : A.y q (A.sim z t) = z t) :
    A.sim z (t+1) = (A.arm v).real.fluid q (A.sim z t) := by
  obtain ⟨hx,hp⟩ := h.simulation z t
  rw [h.sent,h.regular_mean v hx hp,he];rfl

end Legal
end Competing.Memory.Hardware
