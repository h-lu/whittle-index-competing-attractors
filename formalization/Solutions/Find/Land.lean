module
public import Solutions.Find.Sensitivity

/-! An explicit two-variable landing radius, for state and
quota together. It gives a rational modulus for the trace. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory
namespace Calendar
variable {n t : ℕ} {P : Layout n} {w κ δ ε : ℚ} {β q : ℝ}

def expansion (n : ℕ) := gain (size (2*n) (memory n)) ^ (land*period n)
theorem expansion_one (n) : (1:ℝ) ≤ expansion n := by
  rw [expansion,Nat.cast_pow];exact one_le_pow₀ (gain_one _)

namespace Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {θ : Trim C.n} {v : Values C.n} {i : Fin C.n}

variable {r : ℝ}

theorem Aligned.move {y : ℝ} (ha : C.Aligned on w δ β t y) (γ : ℝ) :
    C.Aligned on w δ γ t y := by
  refine ⟨ha.active,fun i hi => Eq.trans (ha.fixed i hi) ?_⟩
  unfold mask
  split
  · rfl
  next j hj =>
    by_cases h : i = j
    · subst j
      have he : t ≡ Calendar.slot i.succ [MOD period C.n] := by
        rw [find_iff.mp hj]; exact (Nat.mod_modEq ..).symm
      have hn : C.group i ≠ C.inp := fun h => hi ⟨h,he⟩
      simp only [state,clone,locked,ite_eq_right hn]
    simp [h]

namespace Setting
variable (h : C.Setting on) (hp : C.layout.Room w δ)
    (hb : (C.layout.board w δ).Built ε θ)
include h hp hb

theorem local_landing (hq : inBand δ ε q) (hr : inBand δ ε r) (v : Values C.n)
    (j : ℕ) {x : Space C.n} (hx : simplex x) {s : ℝ}
    (hd : tv x (C.trace on w δ ε θ r j) ≤ s) (ht : |q-r| ≤ s)
    (hs : 4 * (expansion C.n:ℝ) * s ≤ (ε:ℝ) * δ) :
    (((C.rig w δ ε θ).arm v).real.fluid q)^[land*period C.n] x =
      C.trace on w δ ε θ q j := by
  let b := (C.rig w δ ε θ).β
  have hu : simplex (C.trace on w δ ε θ r j) := (h.cycle hp hb hr).simplex j
  have hv : simplex (C.trace on w δ ε θ q j) := (h.cycle hp hb hq).simplex j
  have hc := h.cycle hp hb hq
  have he : (((C.rig w δ ε θ).arm v).real.fluid q)^[land*period C.n]
      (C.trace on w δ ε θ q j) = C.trace on w δ ε θ q j :=
    (hc.iterate v j _).trans (hc.periodic (land_same ..))
  refine Eq.trans (h.valid.matching (on := on) (β := b q) (r := j) hb hx hv (land_bound C.n) ?_ ?_) he
  · intro t htt
    have ha := hb.measure_bound (v := v) hx hu hd ht htt.le
    rw [h.read_trace hp hb hr v j t] at ha
    refine (h.margin hp (hb.parameter hr) (ha.trans ?_)).move _
    have he : 0 < (ε:ℝ) := hb.legal.eps_real
    rw [div_le_iff₀ he]
    rw [expansion,Nat.cast_pow] at hs
    linarith
  intro t _
  rw [h.read_trace hp hb hq v j t]
  exact h.margin hp (hb.parameter hq)
    (by rw [sub_self,abs_zero];linarith [hp.lower])

theorem certified_radius {a : ℚ} (ha : 0 < a)
    (hs : 4 * (expansion C.n:ℚ) * a ≤ ε * δ) : C.Radius on w δ ε θ a := by
  have hl : 1 ≤ (expansion C.n:ℚ) := by exact_mod_cast expansion_one C.n
  refine ⟨ha,by linarith [mul_le_mul_of_nonneg_right hl ha.le],fun q hq j x hx => ?_⟩
  exact h.local_landing hp hb hq hq _ j hx.1 hx.2 (by simp [Rat.cast_nonneg.mpr ha.le])
    (by exact_mod_cast hs)

theorem trace_distance (hq : inBand δ ε q) (hr : inBand δ ε r)
    (hs : 4 * (expansion C.n:ℝ) * |q-r| ≤ (ε:ℝ) * δ) (j) :
    tv (C.trace on w δ ε θ q j) (C.trace on w δ ε θ r j) ≤
      (expansion C.n:ℝ)*|q-r| := by
  let x := C.trace on w δ ε θ r j
  let p := C.values on w δ ε
  have hx : simplex x := (h.cycle hp hb hr).simplex j
  have hd : tv x x ≤ |q-r| := (tv_self _).trans_le (abs_nonneg _)
  have he := h.local_landing hp hb hq hr p j hx hd le_rfl hs
  have hl := h.local_landing hp hb hr hr p j hx hd (by simp) hs
  have hh := Arm.propagate (hb.legal.stochastic p) hd (le_refl |q-r|) (land*period C.n)
  rw [he,hl] at hh
  rwa [expansion,Nat.cast_pow]

end Setting
end Circuit
end Calendar
end Competing
