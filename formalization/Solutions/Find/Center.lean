module
public import Solutions.Find.Entry

/-! Evaluate the selected reference point by explicit finite
simulation from the stationary row and the prescribed waveform. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Alg
variable {X U : Type} [Primcodable U] {u : X → U}
namespace Calendar
open Memory
variable {n : ℕ} {w δ : ℚ} {ε : X → ℚ}


theorem numeral (n : ℕ) : QR u (fun _ => (n:ℝ)) := (PR.const n).nr

theorem fixed_full (n t) : QR u (fun _ => full n t) := by
  unfold full;split
  · exact QR.one
  exact QR.zero

theorem fixed_loss (B : Board n) (t) : QR u (fun _ => B.loss (full n) t) := by
  unfold Board.loss
  apply QR.fsum
  intro k
  unfold Board.damp;split
  · exact QR.zero
  have hf := fixed_full (u := u) n (back t k)
  have hi : QR u (fun _ => (1:ℝ)/5) := QR.one.div (by simpa using numeral (u := u) 5)
  have hj : QR u (fun _ => (4:ℝ)/5) := QR.four.div (by simpa using numeral (u := u) 5)
  exact ((hi.min (hf.max QR.zero)).mul (PR.const (B.slope true k)).qr).add
    ((hj.min ((hf.minus hi).max QR.zero)).mul (PR.const (B.slope false k)).qr)

theorem fixed_base (B : Board n) (t) :
    QR u (fun _ => B.base (full n) 0 t) := by
  have hd := (PR.const (u := u) B.δ).qr
  have hm : QR u (fun _ => mean n (full n) t) :=
    (QR.fsum (samples n) (f := fun _ k => full n (back t k)) (fun _ => fixed_full ..)).div
      (by simpa using numeral (u := u) 1000)
  exact ((hd.minus QR.zero).add (fixed_loss B t)).minus ((QR.one.add (QR.two.mul hd)).mul hm)

namespace Circuit
variable {I : Type} [Fintype I] (C : Circuit I) (on : I → Bool)
  {θ : X → Trim C.n}

theorem fixed_mask (w t i) : QR u (fun _ => mask (C.state on w 0) t i) := by
  unfold mask
  split
  · exact QR.zero
  split_ifs
  · simp only [state,clone,locked,zero_div,ite_self,sub_zero]
    exact (PR.const _).qr
  · exact QR.one
  exact QR.zero

theorem fixed_schedule (w δ t) : QR u (fun _ => C.schedule on w δ 0 t) := by
  unfold schedule Board.wave Board.emitted
  refine (fixed_base _ _).add ((PR.const _).qr.mul (QR.fsum _ ?_))
  exact fun _ => QR.fsum _ fun _ => (C.fixed_mask on _ _ _).mul (PR.const _).qr

theorem center_pr
    (h : Readable u (fun x => C.rig w δ (ε x) (θ x))) :
    VR u (fun x => C.centerPt on w δ (ε x) (θ x)) := by
  simp only [centerPt,trace,orbit,site,reading,settingAt,Hardware.β,sub_self,zero_div]
  exact h.simulation (z := fun _ => C.schedule on w δ 0) (C.fixed_schedule on w δ) _

end Circuit
end Calendar
end Competing
