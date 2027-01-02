module
public import Solutions.Kick.Steering

/-! The trigger uses the rational site as its fixed centre. Its
radius is small both relative to the common radius and relative to
the distance from the neutral orbit, on the same quota band. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Competing.Memory
open scoped Classical
namespace Competing.Calendar.Circuit
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {w δ ε κ : ℚ} {θ : Trim C.n} {U : SetUp C.n} {q : ℝ}

structure Control (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n)
    (U : SetUp C.n) : Prop extends C.Config on w δ ε θ U where
  steer : C.Steering on w δ ε θ U.radius U.triggerRadius
  small : ∀ q ∈ U.J.closed, |q-1/2| ≤ U.triggerRadius
  near : ∀ q ∈ U.J.closed,
    tv (C.trace on w δ ε θ q (pulse C.n)) (realVec U.center) ≤ (U.triggerRadius:ℝ)/2

theorem packed_pi {m p} (A : Hardware m p) (v T) : (A.pack v T).π = A.π := rfl

namespace Control
variable (h : C.Control on w δ ε θ U)
include h

theorem tight : 2*(U.triggerRadius:ℝ) < U.radius := by exact_mod_cast h.steer.2.1
theorem positive : 0 < (U.triggerRadius:ℝ) := Rat.cast_pos.mpr h.steer.1

theorem phase_mem (hq : q ∈ U.J.closed) :
    C.trace on w δ ε θ q (pulse C.n) ∈ (C.model on w δ ε θ U).H q := by
  rw [h.sites hq]
  exact mem_image.mpr ⟨pulse C.n,mem_range.mpr (pulse_lt C.n),rfl⟩

theorem inside (hq : q ∈ U.J.closed) :
    let A := C.model on w δ ε θ U
    A.trigger ⊆ A.A₁ q := by
  intro A x hx
  refine ⟨_,h.phase_mem hq,hx.1,?_⟩
  have ht : tv x (realVec U.center) ≤ U.triggerRadius := hx.2
  refine (tv_triangle x (realVec U.center) _).trans ?_
  rw [tv_symm (realVec U.center)]
  change _ ≤ (U.radius:ℝ)
  linarith [h.near q hq,h.tight,h.positive]

theorem pulse_law : Candidate.pulse (C.model on w δ ε θ U) := by
  obtain ⟨k,hk⟩ := h.steer.2.2
  let e := (U.triggerRadius:ℝ)
  have he : 0 < e := h.positive
  refine ⟨h.center_simplex,h.steer.1,k+1,e/2,by omega,_root_.half_pos he,fun q hq =>
    ⟨h.inside hq,⟨_,h.phase_mem hq,?_⟩,?_⟩⟩
  · change tv (C.trace on w δ ε θ q (pulse C.n)) (realVec U.center) + e/2 ≤ e
    linarith [show tv (C.trace on w δ ε θ q (pulse C.n)) (realVec U.center) ≤ e/2 from h.near q hq]
  intro x hx
  have hh : tv x (C.centerPt on w δ ε θ) ≤ e := by rw [← h.center];exact hx.2
  obtain ⟨hi,hp,ha⟩ := hk q (h.small q hq) x hh
  have hl : e/2 ≤ 2*e := by linarith
  let M := C.model on w δ ε θ U
  have hD : M.D = ((C.rig w δ ε θ).arm (C.values on w δ ε)).real := rfl
  have hπ : M.π = (C.rig w δ ε θ).π := packed_pi (C.rig w δ ε θ) (C.values on w δ ε) U
  have hr : M.pulseRank = kick (2*C.n) (memory C.n) := rfl
  dsimp only [M] at hD hπ hr
  dsimp only
  rw [hD,hπ,hr]
  refine ⟨⟨C₁ (2*C.n) (memory C.n),hl.trans hi.le⟩,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    have hfinal := le_trans (add_le_add (le_refl _) hl) hp.le
    unfold Kick.post at hfinal
    exact hfinal
  intro j hj
  have hv := ha j hj
  rw [← h.center] at hv
  unfold Kick.post at hv
  exact le_trans (show e + e/2 ≤ 2*e by linarith) hv.le

theorem outside :
    (U.triggerRadius:ℝ) + 2*ε*δ < tv (realVec U.center) (C.rig w δ ε θ).π := by
  have ha := (h.setting.cycle h.room h.built (Setting.half_band h.room h.built)).apart le_rfl
  have hb : (U.radius:ℝ) ≤ (ε:ℝ)*δ/2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h.rad.small
  have hi : 0 < (ε:ℝ) := h.built.legal.eps_real
  have hd : (δ:ℝ) < 1/10000 := h.built.valid.delta.2
  rw [h.center]
  exact lt_trans (by linarith [h.tight,mul_lt_mul_of_pos_left hd hi] :
    (U.triggerRadius:ℝ)+2*ε*δ < 2*ε) ha

theorem zone :
    let A := C.model on w δ ε θ U
    Capacity.Zone A h.built.legal.Q (memory C.n+2) (fun q => (1+(ε:ℝ))*(A.a-q))
      ((ε:ℝ)*(ε*δ/2)^2) :=
  h.family.zone h.cost h.regions h.outside

theorem swap (hw : C.layout.Order w κ δ) :
    (C.model on w δ ε θ U).swapLands :=
  h.built.lands (hw.near 0 (by have he : 0 < (κ:ℝ) := Rat.cast_pos.mpr hw.error;positivity))
    (C.values on w δ ε) h.range

theorem comparison (hw : C.layout.Order w κ δ) :
    let A := C.model on w δ ε θ U
    ∃ c, Candidate.permanentComparison A A.J.closed A.Vstar c :=
  h.zone.compare (h.swap hw)

end Control
end Competing.Calendar.Circuit
