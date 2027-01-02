module
public import Solutions.Coupling.Alone

/-! Realization of the winning isolated ascent. The earliest clear string pins the labelled C actions and the no-fire margin propagates the exact prefix through the crossing. -/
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

local notation "Y₀" => probe A r a false b.K z
local notation "Y₁" => probe A d a true b.K z
local notation "R₂" => Colony.residue nn r
namespace ValidRun
variable (h : ValidRun U w δ ε θ κ η b T z)
include h

variable {g : ℕ}

theorem zero_string (o : FromZero U w δ ε θ b x z a)
    (hv : Attempt.resets A a T g b.K z) (he : Spot A (range L) a b.K d t z)
    (hs : a+g ≤ t) (ht : t ≤ T) :
    ∃ j, t-g+blockLen nn ≤ j ∧ j ≤ t ∧
      ∀ u, j ≤ u+blockLen nn → u < j → R u → synced A b x z d a false u := by
  have hp := hv d (mem_range.mp he.phase) false (t-g) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : g ≤ t)] at hp
  obtain ⟨j,hj,hu,hp⟩ := hp he.first.2.2.2
  refine ⟨j,hj,hu,?_⟩
  intro u hl hh hd
  have hs' := hp u hl hh hd
  have ha : a ≤ u := by omega
  have hc : Common (X u) (probe A d a false b.K z u) :=
    common (by have := o.late.early;unfold start at this;omega)
  have h₀ := h.at_zero o.late.late (o.set d) ha (by omega) hd hs'
  intro i hi
  exact (zero h.fit.legal h₀ i hi).trans (Attempt.pin (init := false)
    (x := probe A d a false b.K z u) (act := policy R a false b.K u (probe A d a false b.K z u))
    h.fit.mass hs' ((hc.lane_eq i).mp hi)).symm

theorem winner (o : FromZero U w δ ε θ b x z a)
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (he : Spot A (range L) a b.K d t z)
    (hz : Attempt.flank A d t l D z) (hs : a+l ≤ t) (ht : t+l ≤ T)
    (hl : 2*g+2*S ≤ l) :
    rise (X t) b.K := by
  obtain ⟨j,hj,hjt,hp⟩ := h.zero_string o hv he (by omega) (by omega)
  have hr := he.first.2.1
  have hh : R₁+4*S ≤ a := o.late
  have hg : 0 < t := by have := early ha;omega
  have hf (u) (h₁ : j ≤ u) (h₂ : u ≤ t) (hu : R u) : focused nn Vₜ u := by
    intro v hv' hh' hp'
    have he' : R v := by_contra fun hn => hp'.ne'
      (h.alone o ha hv he hz hs ht (by omega) (by omega) (by omega) hn)
    exact shrink (he'.trans hu.symm)
  refine (same_alarm hg (h.propagate o.late.early (by omega : a ≤ j) hjt hr ?_ hp)).mpr
    he.first.2.2.1
  intro u h₁ h₂ hu
  have hm := hf u h₁ h₂ hu
  exact ⟨hm,h.low_line o.late (fun _ hv hs _ => o.gates _ hv hs)
    (fun _ hu hl _ => by linarith [h.before_zero o he.none (by omega) hu (hl.trans_le h₂)])
    (by omega) (by omega) hu hm⟩

end ValidRun

end Empirical
end Competing
