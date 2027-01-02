module
public import Solutions.Signal.Distance
public import Solutions.Locked.Site

/-! The neutral baseline and the lifted exact wave as zero-innovation reference paths for the same quota. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Empirical Calibration
namespace Signal
variable {m p n : ℕ} {P : Plan m p} {A : Hardware m p}
variable {v : V (size m p)} {b : Budget} {t : ℕ}

open Calendar Mass
variable {B : Board n} {ε : ℚ} {θ : Trim n} {w : Bool → Fin n → ℚ} {a : Bool}
local notation "nn" => 2*n
local notation "L" => period n
local notation "H" => B.apparatus ε θ
local notation "Q" => B.table.make ε θ
local notation "D" => Node (2*n) (memory n)
local notation "Vn" => V (size (2*n) (memory n))

variable {e : ℕ → V (size (2*n) (memory n))} {l T : ℕ} {η : ℝ}

variable {x : ℕ → Space n} {q : ℝ} {i : Fin n} {k : Step n}
local notation "Y" => Hardware.y H q ∘ x
local notation "s₀" => Hardware.measured H ∘ x
local notation "Z" => inputs B ε θ q x
local notation "X" => readings B ε θ q x

variable {z : ℕ → Space n} {u s : ℕ}
local notation "Y'" => Hardware.y H q ∘ z
local notation "S" => Calendar.span n

theorem center_value (h : B.Built ε θ) (q) :
    (H).y q (H).π = (B.δ:ℝ) - (H).β q := by
  rw [Hardware.y,scan_eq,h.legal.center_real h.balanced,h.offset,Hardware.β]
  have he := h.legal.eps_real
  field_simp;ring

theorem neutral (h : B.Built ε θ) (hq : |(H).β q| ≤ (B.δ:ℝ)/20) :
    Path B ε θ q (fun _ => (H).π) 0 := by
  refine ⟨h,fun _ => h.legal.simplex,fun _ => ?_,rfl,fun _ => by simp [Competing.mass]⟩
  have hw : 8 ≤ (H).w (d0 (2*n)) := by
    change 8 ≤ (B.width (d0 (2*n)):ℝ)
    rw [B.width₀];exact_mod_cast h.valid.enough
  rw [show (Q).device = H from rfl,Pi.zero_apply]
  rw [h.legal.regular_mean 0 h.legal.simplex h.legal.ctrl_real,center_value h,
    show clip 1 (-((B.δ:ℝ) - (H).β q)) = 0 from read_zero
      (by linarith [(abs_le.mp hq).2,h.valid.delta.1]),
    h.legal.quiet (by linarith [(abs_le.mp hq).1,h.valid.delta.2] : (B.δ:ℝ) - (H).β q ≤ (H).w (d0 (2*n))),
    add_zero,add_zero,h.legal.invariant_mean]

theorem Path.baseline (h : Path B ε θ q x e) (hq : |(H).β q| ≤ (B.δ:ℝ)/20)
    (ht : 2*S < t) (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ u, t ≤ u+2*S → u < t → activity Y u = 0)
    (hg : ∀ u, t ≤ u+2*S → u < t → ∀ i, B.gates Y u i = 0) :
    ‖x t-(H).π‖ ≤ amplify h.built * η := by
  apply h.matching (neutral h.built hq) ht he
  · intro u hu hl
    rw [hv u hu hl,activity,comp_apply,center_value h.built]
    exact (read_zero (by linarith [(abs_le.mp hq).2,h.built.valid.delta.1])).symm
  intro u hu hl i
  rw [hg u hu hl i,Board.gates,comp_apply,center_value h.built]
  have hh : B.z i ((B.δ:ℝ)-(H).β q) = 0 := by
    apply read_zero
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.built.valid.start_pos i,(abs_le.mp hq).1,
      h.built.valid.delta.2]) h.built.valid.lam.le
  rw [hh,sub_self,abs_zero]
  exact (norm_nonneg _).trans (he t (by omega) le_rfl)

variable {layout : Layout n} {width δ : ℚ} {r : Fin n → ℝ}

theorem periodic_path (hc : Cycle layout width δ ε θ q r) :
    Path (layout.board width δ) ε θ q (orbit layout width δ ε θ q r) 0 :=
  ⟨hc.built,hc.simplex,fun u => by
    rw [show ((layout.board width δ).table.make ε θ).device =
      (layout.board width δ).apparatus ε θ from rfl,Pi.zero_apply,add_zero]
    exact (hc.step 0 u).symm,rfl,fun _ => by simp [Competing.mass]⟩

theorem orbit_bound (h : Path (layout.board width δ) ε θ q x e)
    (hc : Cycle layout width δ ε θ q r)
    (ht : 2*S < t) (he : ∀ u, t ≤ u+2*S → u ≤ t → ‖e u‖ ≤ η)
    (hv : ∀ u, t ≤ u+2*S → u < t →
      activity (((layout.board width δ).apparatus ε θ).y q ∘ x) u = Calendar.full n u)
    (hg : ∀ u, t ≤ u+2*S → u < t → ∀ i,
      |(layout.board width δ).gates (((layout.board width δ).apparatus ε θ).y q ∘ x) u i-mask r u i| ≤ η) :
    ‖x t-orbit layout width δ ε θ q r t‖ ≤ amplify h.built * η := by
  apply h.matching (periodic_path hc) ht he
  · intro u hu hl
    rw [hv u hu hl,activity,comp_apply,hc.measured]
    exact (hc.scalar.active u).symm
  have hh : ((layout.board width δ).apparatus ε θ).y q ∘ orbit layout width δ ε θ q r =
      Calendar.reading layout width δ ε θ q r := funext hc.measured
  rw [hh,Calendar.reading,hc.scalar.gates]
  exact hg

end Signal
end Competing
