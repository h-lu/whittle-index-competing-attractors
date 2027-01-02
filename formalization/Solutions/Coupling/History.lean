module
public import Solutions.Coupling.Guard

/-! An empirical trajectory with the physical table satisfies the row estimates throughout the comparison interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar Calendar.Logic.Table.Frame Island
variable {I : Type} [Fintype I] {U : Logic.Table I}
variable {a d r l s T : ℕ} {κ : ℝ} {w δ ε : ℚ} {θ : Trim U.circuit.n}
  {x : Row (2*U.circuit.n) (memory U.circuit.n) b.N}
  {z : Film (2*U.circuit.n) (memory U.circuit.n) b.N} {init : Bool}
local notation "nn" => U.circuit.n
local notation "B₁" => U.circuit.layout.board w δ
local notation "A" => Memory.Table.make (Board.table B₁) ε θ
local notation "D" => (δ:ℝ)
local notation "β₀" => Hardware.β (Board.apparatus B₁ ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z
local notation "R" => Colony.residue nn d
local notation "Y" => probe A d a init b.K z
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => Calendar.span nn
local notation "J" => rounds w
local notation "R₁" => Logic.Table.readyAt nn J (start nn)


structure ValidRun (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (κ η : ℝ)
    (b : Budget) (T : ℕ) (z : Film (2*U.circuit.n) (memory U.circuit.n) b.N) : Prop
    extends Run (U.circuit.layout.board w δ) ε θ κ η b T z where
  gains : U.Gains
  tiny : (w:ℝ) ≤ 1/10000

namespace ValidRun
variable (h : ValidRun U w δ ε θ κ η b T z)
include h

theorem frame : U.Frame w δ β₀ (2*κ) Vₜ Yₜ (start nn) T J := by
  have hh : D ≤ κ := h.kappa
  have he : 2*κ ≤ (w:ℝ)/10000 := h.tight
  have hv : 0 < (w:ℝ) := h.fit.built.valid.lam
  have hp : |β₀| ≤ D/20 := h.fit.quota
  refine ⟨⟨h.gains,h.fit.built.safe,h.fit.built.valid,by linarith,?_⟩,
    h.track,h.stable,h.narrow,h.tiny,h.height⟩
  intro t ht hu
  exact (h.track (x := x)).delay t ht hu |>.trans he

theorem clear (ht : R₁ ≤ t) (hu : t ≤ T) (hf : focused nn Vₜ t)
    (hc : Logic.Table.marked nn T Vₜ (t-L) →
      U.Cold w δ Yₜ (t-L) ∨ U.Steady w δ Yₜ (t-L)) :
    noEffect (b := b) B₁ X b.K t :=
  h.no_effect (by unfold Logic.Table.readyAt at ht;omega) hu
    (h.frame.source ht hu hf (h.frame.no_fire ht hu hf hc))

theorem shadow (ht : R₁ ≤ t) (hu : t ≤ T) (hp : u ≤ T)
    (hl : t ≤ u+2*S) (hh : u ≤ t+2*S) (hv : 2/100 ≤ Vₜ u)
    (he : t ≡ u [MOD H]) : focused nn Vₜ t := by
  intro j hj hj' hv'
  refine by_contra fun hd => hv'.ne' ?_
  exact (h.track (x := x)).silence h.stable h.fit.built.safe h.narrow
    (by change start nn + Calendar.after nn (Calendar.count nn) J ≤ j
        unfold Logic.Table.readyAt at ht;omega) (by omega) hp (by omega) (by omega) hv
    (fun hx => hd (hx.trans he.symm))

end ValidRun

end Empirical
end Competing
