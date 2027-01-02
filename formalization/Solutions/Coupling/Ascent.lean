module
public import Solutions.Coupling.Winner

/-! The winning marker stays strictly within the startup range on both sides of the crossing. Its aligned non-input slots remain strictly off through memory expiry. -/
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

theorem ascent (ha : prepared nn J a) (ht : a ≤ t) (hb : t ≤ T) (hr : R t)
    (hx : rise (X t) b.K) (hv : ∀ u, a ≤ u+2*S → u < t → R u → Vₜ u ≤ 66/100)
    (h₁ : t ≤ u+100*S) (h₂ : u ≤ t+100*S) (hu : u ≤ T) (hd : R u) :
    Vₜ u ∈ Set.Icc (63/100:ℝ) (67/100) := by
  have hl := ha.late
  unfold margin at hl
  have hm := h.track (x := x)
  have hh := (h.near_rise (x := x) (ha.early.trans ht) hb).1 hx
  have he := hm.nearby h.stable (by omega) hb (by linarith [hm.threshold h.stable])
    (by omega) (by omega) hu (hd.trans hr.symm)
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := preceding (by omega : S ≤ t) d
  have hs := hm.nearby h.stable (by omega) hb (by linarith [hm.threshold h.stable])
    (by omega) (by omega) (hv₂.le.trans hb) (hv₃.trans hr.symm)
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hs).1,
    hv v (by omega) hv₂ hv₃]

theorem stays (ha : prepared nn J a) (ht : a ≤ t) (hb : t ≤ T) (hr : R t)
    (hx : rise (X t) b.K) (hv : ∀ u, a ≤ u+2*S → u < t → R u → Vₜ u ≤ 66/100)
    (h₁ : a ≤ u+2*S) (h₂ : u ≤ t+100*S) (hu : u ≤ T) (hd : R u) :
    Vₜ u ≤ 7/10 := by
  rcases lt_or_ge u t with hl|hl
  · linarith [hv u h₁ hl hd]
  linarith [(h.ascent ha ht hb hr hx hv (by omega) h₂ hu hd).2]

theorem hush (ha : prepared nn J a) (ht : a ≤ t) (hb : t ≤ T) (hr : R t)
    (hx : rise (X t) b.K) (hv : ∀ u, a ≤ u+2*S → u < t → R u → Vₜ u ≤ 66/100)
    (hp : ∀ s, a ≤ s+2*S → s+H ≤ a → R s → U.Cold w δ Yₜ s)
    (hs : a ≤ s+2*S) (h₁ : t ≤ s+80*S) (h₂ : s+H ≤ t+80*S) (hu : s+H ≤ T) (hd : R s) :
    U.Cold w δ Yₜ s := by
  have hl : R₁+4*S ≤ a := ha
  have hz := (h.ascent ha ht hb hr hx hv (by omega) (by omega) (by omega) hd).1
  exact h.frame.cold (by omega) hp
    (fun u hv' hu' he => h.stays ha ht hb hr hx hv hv' (by omega) (by omega) he)
    hu hs le_rfl hd ⟨s,by omega,by omega,by omega,by linarith,Nat.ModEq.rfl⟩

end ValidRun

end Empirical
end Competing
