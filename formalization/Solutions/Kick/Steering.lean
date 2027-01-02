module
public import Solutions.Kick.Margin

/-! Uniform control from every point in a small closed ball about
the exact site at quota one half. The quota interval will be
selected only after the two radii. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Competing.Memory
namespace Competing.Calendar
variable {n : ℕ} {B : Board n} {ε : ℚ} {θ : Trim n}

theorem Board.Built.half_fixed (h : B.Built ε θ) (p : Values n) :
    let A := B.apparatus ε θ
    (A.arm p).real.fluid (1/2) A.π = A.π := by
  let A := B.apparatus ε θ
  have he : A.y (1/2) A.π = B.δ := by
    rw [Hardware.y,scan_eq,h.legal.center_real h.balanced,h.offset,add_sub_cancel_left,
      mul_div_cancel_left₀ _ h.legal.eps_real.ne']
  have hw : 8 ≤ A.w (d0 (2*n)) := by
    change 8 ≤ (B.width (d0 (2*n)):ℝ)
    rw [B.width₀];exact_mod_cast h.valid.enough
  change (A.arm p).real.fluid (1/2) A.π = A.π
  rw [h.legal.regular_mean p h.legal.simplex h.legal.ctrl_real,he,
    show clip 1 (-(B.δ:ℝ)) = 0 from read_zero (by linarith [h.valid.delta.1]),
    h.legal.quiet (by linarith [h.valid.delta.2] : (B.δ:ℝ) ≤ A.w (d0 (2*n))),
    add_zero,h.legal.invariant_mean]

namespace Circuit
open Kick
variable {X : Type} [Fintype X] {C : Circuit X} {on : X → Bool}
  {w κ δ : ℚ} {θ : Trim C.n} {a : X} {u e : ℚ}

def Steering (C : Circuit X) (on : X → Bool) (w δ ε : ℚ) (θ : Trim C.n) (u e : ℚ) :=
  let A := C.rig w δ ε θ
  let D := (A.arm (C.values on w δ ε)).real
  let z := C.centerPt on w δ ε θ
  0 < e ∧ 2*e < u ∧ ∃ k : ℕ, ∀ q, |q-1/2| ≤ (e:ℝ) → ∀ x, tv x z ≤ e →
    Steers D (kick (2*C.n) (memory C.n)) (C₁ (2*C.n) (memory C.n)) z A.π u k e q x

theorem Setting.steer (h : C.Setting on) (hw : Tuned C.layout w κ δ)
    (ha : C.Alarm a) (hb : (C.layout.board w δ).Built ε θ)
    (hu : 0 < u) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ e : ℚ, 0 < e → (e:ℝ) ≤ r → C.Steering on w δ ε θ u e := by
  have hc := h.cycle hw.room hb (half_band hw.room hb)
  let p := C.values on w δ ε
  let z := C.centerPt on w δ ε θ
  let A := C.rig w δ ε θ
  let D := (A.arm p).real
  let r := kick (2*C.n) (memory C.n)
  let i := C₁ (2*C.n) (memory C.n)
  have hp : D.period (1/2) z (period C.n) := hc.period_exact p (pulse C.n)
  have hi : 0 < Kick.change r i (1/2) z := hc.acts
  obtain ⟨k,hk⟩ := returns hc hw ha p
  have hj : post D r (1/2) z k = A.π := hk
  have h₀ : 0 < (u:ℝ) := Rat.cast_pos.mpr hu
  have hh := Kick.robust (hb.legal.stochastic p) hp (long _) (hb.half_fixed p) hj h₀ hi
  obtain ⟨s,hs,hv⟩ := Metric.eventually_nhds_iff.mp
    (Kick.neighborhood (P := fun f q x => Steers D r i z A.π u k f q x) hh)
  filter_upwards [eventually_lt_nhds hs,eventually_lt_nhds (_root_.half_pos h₀)]
    with t ht ht' e he he'
  have he₀ : 0 < (e:ℝ) := Rat.cast_pos.mpr he
  exact ⟨he,by exact_mod_cast (show 2*(e:ℝ) < u by linarith),k,
    hv (y := e) (by rw [Real.dist_eq,sub_zero,abs_of_pos he₀];linarith) he₀.le⟩

end Circuit
end Competing.Calendar
