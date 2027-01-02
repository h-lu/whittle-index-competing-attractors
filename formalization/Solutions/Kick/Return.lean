module
public import Solutions.Kick.Descent

/-! Extinction of the scalar readings and recovery of the entire
reference law after one additional word length. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Competing.Memory
namespace Competing.Calendar.Kick
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n} {z : ℕ → Space n}

theorem Run.lands (h : Run B ε θ z)
    (hs : ∃ s, ∀ t, s ≤ t → activated (cutoff B ε θ z) t = 0 ∧ cutoff B ε θ z t ≤ 8) :
    ∃ t, date n < t ∧ z t = (B.apparatus ε θ).π := by
  obtain ⟨s,hs⟩ := hs
  let t := date n + s + (memory n + 2)
  refine ⟨t,by unfold t;omega,h.device.legal.silent_lands
    (u := insert n (activated (cutoff B ε θ z))) (q := 1/2)
    (by unfold t;omega) (h.simplex _) (fun r _ _ => h.follows r) ?_⟩
  intro r hr _
  obtain ⟨hl,hu⟩ := hs r (by unfold t at hr;omega)
  refine ⟨(ite_eq_right (by unfold t at hr;omega : r ≠ date n)).trans hl,hu.trans ?_⟩
  change 8 ≤ (B.width (d0 (2*n)):ℝ)
  rw [B.width₀];exact_mod_cast h.device.valid.enough

variable {X : Type} [Fintype X] {C : Circuit X} {w κ δ : ℚ}
  {v y : ℕ → ℝ} {a : X}
theorem Trial.extinction (h : Trial (C.layout.board w δ) v y)
    (hw : Tuned C.layout w κ δ) (ha : C.Alarm a) :
    ∃ s, ∀ t, s ≤ t → v t = 0 ∧ y t ≤ 8 := by
  obtain ⟨s,hs,he,hu⟩ := h.crossed hw ha
  let B := C.layout.board w δ
  have hd : 0 < (B.δ:ℝ)/10 := by linarith [show 0 < (B.δ:ℝ) from h.valid.delta.1]
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / ((B.δ:ℝ)/10))
  have hv (t) (ht : s + j * blockLen C.n ≤ t) : v t = 0 := by
    by_cases hm : t ≡ 0 [MOD period C.n]
    · have hh := h.track t
      refine hh.gone hw.stable h.safe hs ((div_lt_iff₀ hd).mp hj) ht le_rfl ?_
      intro x hx hx' hr
      exact ⟨(hh.delay x (by unfold margin at hs;omega) hx').trans
        (by linarith [h.valid.delta.1]),(h.small_block hw hs hu hx ((hr.trans hm).trans he.symm)).1⟩
    exact of_not_not fun hn => hm ((h.all_points ha.valid hw t).1 hn)
  refine ⟨s+j*blockLen C.n+span C.n,fun t ht => ⟨hv t (by omega),?_⟩⟩
  exact (h.track t).off hw.stable (by omega) le_rfl fun r hr _ => hv r (by omega)

variable {θ : Trim C.n} {x : Fin C.n → ℝ}
theorem returns (h : Cycle C.layout w δ ε θ (1/2) x)
    (hw : Tuned C.layout w κ δ) (ha : C.Alarm a) (p : Values C.n) :
    let A := C.rig w δ ε θ
    let D := (A.arm p).real
    let c := orbit C.layout w δ ε θ (1/2) x (pulse C.n)
    ∃ k : ℕ, (D.fluid (1/2))^[k] (D.rankedMean (kick (2*C.n) (memory C.n)) (1/2) c) = A.π := by
  have hv := trial h p
  dsimp only at hv
  obtain ⟨t,ht,hr⟩ := (path_run h p).lands (hv.extinction hw ha)
  rw [later_state h p ht] at hr
  exact ⟨t-(date C.n+1),hr⟩

end Competing.Calendar.Kick
