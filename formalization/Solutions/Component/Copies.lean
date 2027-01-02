module
public import Solutions.Component.Spread

/-! Synchronization of all copies without hypotheses on the
adjacent marker. Opposite interference is included in each input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory Function
namespace Competing.Calendar
variable {n t s r j : ℕ} {P : Layout n} {w δ ε : ℚ} {θ : Trim n} {v : Values n} {q : ℝ}

namespace Scene
variable {X : Type} [Fintype X] {C : Circuit X} {a : X}
  {θ : Trim C.n} {v : Values C.n} {x u : Space C.n} {i : Fin C.n}
  (R : Scene C.layout w δ ε θ v q)
variable (ha : C.Response a) (hp : C.ext C.inp = false) (hc : C.NoCrossSelf)
include ha hp hc


theorem spread (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) {j} (he : C.group i = C.group j) :
    |R.row (R.F x) t i - R.row (R.F x) t j| ≤ |R.row x t i - R.row x t j| / 2 := by
  by_cases hi : C.group i = C.inp
  · rw [R.input_row ha hp (R.comp.maps hx) hh hi,
      R.input_row ha hp (R.comp.maps hx) hh (he.symm.trans hi),sub_self,abs_zero]
    positivity
  by_cases hf : C.group i = C.fire
  · have hij := (ha.valid.fire_iff.mp hf).trans (ha.valid.fire_iff.mp (he.symm.trans hf)).symm
    rw [hij,sub_self,sub_self,abs_zero];norm_num
  rw [R.advance_r,R.reads,R.reads,R.compensated ha hp hx ht hh hi,
    R.compensated ha hp hx ht hh (he.symm.trans_ne hi),he]
  refine (read_lip ..).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact Circuit.attenuate hc _ _ hi hf he

theorem sync (hx : x ∈ R.S) (ht : settledDay C.n w ≤ t)
    (hh : R.Live t) {j} (he : C.group i = C.group j) :
    R.row x t i = R.row x t j := by
  have h := ((R.cr t i).sub (R.cr t j)).abs
  obtain ⟨z,hz,hmax⟩ := R.comp.compact.exists_isMaxOn R.comp.nonempty h.continuousOn
  obtain ⟨y,hy,rfl⟩ := R.comp.onto hz
  have hd := R.spread ha hp hc hy ht hh he
  have h1 : |R.row y t i - R.row y t j| ≤ |R.row (R.F y) t i - R.row (R.F y) t j| := hmax hy
  have h2 : |R.row x t i - R.row x t j| ≤ |R.row (R.F y) t i - R.row (R.F y) t j| := hmax hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hd,h1,h2]))

theorem cloned (hx : x ∈ R.S) (ht : R.Side t) :
    R.row x t = C.clone (C.avg (R.row x t)) := by
  apply Circuit.clone_row
  intro i j he
  by_cases hh : R.Live t
  · obtain ⟨s,hs,hs'⟩ := lateDate C.n t (settledDay C.n w)
    obtain ⟨z,hz,hz'⟩ := R.align_r hx hs'.symm
    rw [← hz']
    exact R.sync ha hp hc hz hs ((R.live_iff hs').mpr hh) he
  rw [R.dormant hx ht hh];rfl

end Scene
end Competing.Calendar
