module
public import Solutions.Delay.Kick

/-! A common scalar interface to the true ranked means, including the
single exceptional date. The same memory formula reconstructs the
entire vector, so silence of the responsive controllers implies landing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
namespace Competing.Memory.Hardware
variable {m p : ℕ} {A : Hardware m p} {q : ℝ} {t : ℕ} {b : Age p → ℚ}
  {x : ℕ → V (size m p)} {u : ℕ → ℝ} {v : QVec (size m p)}

namespace Legal
variable (h : A.Legal)

def follows (q : ℝ) (x : ℕ → V (size m p)) (u : ℕ → ℝ) (t : ℕ) :=
  x (t+1) = h.Q.forward (x t) + A.impact 0 (A.command (A.y q (x t)) (u t))

include h

theorem delay (hb : A.Balanced b) (ht : p+2 ≤ t) (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ s, t-(p+2) ≤ s → s < t → h.follows q x u s) :
    A.y q (x t) = (A.offset b:ℝ) - A.β q + A.delayed u (A.y q ∘ x) t := by
  have hv := h.clean_read (a := fun s => A.command (A.y q (x s)) (u s)) ht hx hs hb
  simp only [echo,command_read,← mul_sum] at hv
  rw [y,hv,β,delayed]
  simp only [comp_apply]
  field_simp [h.eps_real.ne']
  ring

theorem alt_mean (v : QVec (size m p)) {z} (hx : Competing.simplex z) (hp : A.Preset z)
    (q) : (A.arm v).real.rankedMean (alternative m p) q z =
      h.Q.forward z + A.impact 0 (A.command (A.y q z) (A.vAlt q z)) := by
  rw [h.ranked_mean]
  exact congrArg _ (congrArg (A.impact 0) (funext (h.alt_amount hx hp q)))

theorem alt_path {z : V (size m p)} (hx : Competing.simplex z)
    (v : QVec (size m p)) (q) :
    let x := fun t => ((A.arm v).real.rankedMean (alternative m p) q)^[t] z
    (∀ t, Competing.simplex (x t)) ∧
    ∀ t, 0 < t → A.Preset (x t) ∧ 2*(A.ε:ℝ) ≤ x t (low m p) ∧
      h.follows q x (A.vAlt q ∘ x) t := by
  let f := (A.arm v).real.rankedMean (alternative m p) q
  have hv (t) : Competing.simplex (f^[t] z) := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [iterate_succ_apply'];exact Arm.ranked_valid (h.stochastic v) ih _ _
  refine ⟨hv,?_⟩
  intro t ht
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hp : A.Preset (f^[t+1] z) := by
    rw [iterate_succ_apply']
    exact A.preset_driven v _ _ (hv t)
  refine ⟨hp,?_,?_⟩
  · dsimp only
    rw [iterate_succ_apply']
    exact Arm.ranked_min (hv t) _ _ _ (h.low_row v)
  exact (iterate_succ_apply' f (t+1) z).trans (h.alt_mean v (hv _) hp q)

theorem alternative_delay {z : V (size m p)} (hb : A.Balanced b)
    (hx : Competing.simplex z) (v : QVec (size m p)) (q) :
    let x := fun t => ((A.arm v).real.rankedMean (alternative m p) q)^[t] z
    let y := A.y q ∘ x
    let u := A.vAlt q ∘ x
    (∀ t, u t ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ t, 0 < t → -(11/10) ≤ y t → u t = clip (1/5) (-y t)) ∧
    ∀ t, p+3 ≤ t → y t = (A.offset b:ℝ) - A.β q + A.delayed u y t := by
  obtain ⟨hv,hf⟩ := h.alt_path hx v q
  exact ⟨fun t => h.alt_range (hv t) q,fun t ht hy => h.alt_small hy (hf t ht).2.1,
    fun t ht => h.delay hb (by omega) (hv _) (fun s hs _ => (hf s (by omega)).2.2)⟩

theorem quiet {z : ℝ} (hz : z ≤ A.w (d0 m)) (k) :
    A.impact k (A.command z 0) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases he : i = d0 m
  · rw [he,h.neutral_impulse,smul_zero]
  have hp (j) : 0 < A.w j := Rat.cast_pos.mpr (h.widths _)
  have h0 : A.inputs z 0 i = 0 := by
    by_cases hi : ref i = true
    · have ht : i < d0 m := lt_of_le_of_ne (of_decide_eq_true hi) he
      have hh : z ≤ tail A.w i := hz.trans (single_le_sum
        (f := A.w) (fun j _ => (hp j).le) (mem_Ioc.mpr ⟨ht,le_rfl⟩))
      simp only [inputs,parts,hi,ite_true,clip,max_eq_right (sub_nonpos.mpr hh),min_eq_right (hp i).le]
    simp only [inputs,parts,ite_eq_right hi,neg_zero,clip]
    have hm : 0 ≤ if i = c1 m then 0 else A.w (c1 m) := by split;exact le_rfl;exact (hp _).le
    rw [max_eq_right (sub_nonpos.mpr hm),min_eq_right (hp i).le]
  rw [command,h0,mul_zero,zero_smul]

theorem silent_lands (ht : p+2 ≤ t) (hx : Competing.simplex (x (t-(p+2))))
    (hs : ∀ s, t-(p+2) ≤ s → s < t → h.follows q x u s)
    (hz : ∀ s, t-(p+1) ≤ s → s < t → u s = 0 ∧ A.y q (x s) ≤ A.w (d0 m)) :
    x t = A.π := by
  rw [h.clean (a := fun s => A.command (A.y q (x s)) (u s)) ht hx hs,add_eq_left]
  refine sum_eq_zero fun k _ => ?_
  have hk := k.isLt
  obtain ⟨he,hl⟩ := hz (t-(k.val+1)) (by omega) (by omega)
  dsimp only
  rw [he,h.quiet hl]

end Legal
end Competing.Memory.Hardware
