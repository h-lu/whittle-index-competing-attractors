module
public import Solutions.Escape.Pool

/-! Arbitrary sequences of feasible pool transfers enter the
scalar equation as additive innovations, without a missing tail. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Topology Function
namespace Competing.Memory
open Node
variable {m p : ℕ} {A : Hardware m p} {v : QVec (size m p)} {q e : ℝ}
  {x : V (size m p)}

namespace Hardware.Legal
variable (h : A.Legal) {t : ℕ} {b : Age p → ℚ}
include h

theorem direct (e : ℕ → ℝ) (t) :
    h.noise (fun u => A.bump 0 (e u)) t = A.bump 0 (e t) := by
  rw [noise,sum_eq_single 0]
  · simp
  · rintro (_|k) _ hn
    · contradiction
    rw [pow_succ,mul_apply_eq_comp,h.forward_bump,map_zero,map_zero]
  simp

theorem impulse_delay {X : ℕ → V (size m p)} {e : ℕ → ℝ}
    (hb : A.Balanced b) (ht : p+3 ≤ t) (hx : ∀ s, Competing.simplex (X s))
    (hs : ∀ s, X (s+1) = A.bump ((A.arm v).real.fluid q (X s)) (e (s+1))) :
    let y := A.y q ∘ X
    y t = (A.offset b:ℝ) - A.β q + A.delayed (fun u => clip 1 (-y u)) y t + e t := by
  have hh := h.measured_delay (v := v) (q := q) (e := fun u => A.bump 0 (e u)) hb
    (by omega : p+2 ≤ t) hx (fun u _ _ => by rw [hs];simp [bump])
  have hn : scan m p (A.bump 0 (e t)) / (A.ε:ℝ) = e t := by
    simp [bump,scan_atom,mul_div_cancel_left₀ _ h.eps_real.ne']
  dsimp only [comp_apply]
  rw [hh,h.direct,hn]
  refine congrArg (· + e t) (congrArg (_ + ·) (sum_congr rfl fun k _ => ?_))
  have hk := k.isLt
  generalize hu : t-(k.val+1) = u
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  have hp : A.Preset (X (u+1)) := by
    rw [hs]
    exact (A.preset_fluid v _ (hx u) q).bump _
  rw [responseAt,h.measured_eq hp,h.φ_clip]
  rfl

theorem interior (v : QVec (size m p)) (q : ℝ) (hx : Competing.simplex x) (i) :
    0 < (A.arm v).real.fluid q x i := by
  have hh (j a) : 0 < (A.arm v).real.P a j i := h.pos v j a i
  have hs : 0 < ∑ j, ∑ a, z q x j a := (Support.priority_total hx q).symm ▸ one_pos
  obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => sum_nonneg fun a _ =>
    Support.priority_pos hx q j a)).mp hs
  obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => Support.priority_pos hx q j a)).mp hj
  rw [Arm.fluid_apply]
  have hn (j a) := mul_nonneg (Support.priority_pos hx q j a) (hh j a).le
  exact (mul_pos ha (hh j a)).trans_le
    ((single_le_sum (fun a _ => hn j a) (mem_univ a)).trans
      (single_le_sum (fun j _ => sum_nonneg fun a _ => hn j a) (mem_univ j)))

end Hardware.Legal
end Competing.Memory
