module
public import Solutions.Coupling.Spot

/-! Off-residue silence through a whole flank of the winning date from the zero basin. Includes a deterministic marginal version before any ascent. -/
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

theorem before_zero (o : FromZero U w δ ε θ b x z a)
    (he : ¬Attempt.any A (range L) a t b.K z) (ht : t ≤ T)
    (hu : a ≤ u+2*S) (hl : u < t) : Vₜ u ≤ 66/100 := by
  rcases lt_or_ge u a with hv|hv
  · rw [o.empty u hu hv];norm_num
  apply (h.near_rise (o.late.early.trans hv) (by omega)).2.1
  intro hx
  have hd := Nat.mod_lt u (length_pos nn)
  have hr : Colony.residue nn (u%L) u := (Nat.mod_modEq ..).symm
  exact he ⟨_,mem_range.mpr hd,u,hv,hl,hr,h.hit o.late.late (o.set _) hv (by omega) hr hx⟩

theorem return_zero (o : FromZero U w δ ε θ b x z a)
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (hs : a ≤ s) (he : ¬Attempt.any A (range L) a (s+g) b.K z)
    (hz : ∀ j, s ≤ j → j ≤ u → j ≡ u [MOD L] → |Z A z j| ≤ D/100)
    (hu : s+g ≤ u) (ht : u < T) : Vₜ u = 0 := by
  have hd := Nat.mod_lt u (length_pos nn)
  have hr : Colony.residue nn (u%L) u := (Nat.mod_modEq ..).symm
  exact h.at_zero o.late.late (o.set _) (by omega) ht.le hr
    (h.return_endpoint ha hd hs hv (fun hh => he ⟨_,mem_range.mpr hd,hh⟩)
      (fun _ h₁ h₂ hr' => hz _ h₁ h₂ (hr'.trans hr.symm)) hu ht hr)

theorem alone (o : FromZero U w δ ε θ b x z a)
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (he : Spot A (range L) a b.K d t z)
    (hz : Attempt.flank A d t l D z) (hs : a+l ≤ t) (ht : t+l ≤ T)
    (hl : g ≤ l) (hu : t+g ≤ u+l) (hu' : u < t+l) (hn : ¬R u) :
    Vₜ u = 0 := by
  apply h.return_zero o ha hv (show a ≤ t-l by omega) _ _ (by omega) (by omega)
  · rintro ⟨j,hj,hx⟩
    exact he.early (by omega) hj hx
  intro j hj hj' hr
  exact (hz j (by omega) (by omega) (fun hm => hn (hr.symm.trans hm))).le

theorem quiet_side (o : FromZero U w δ ε θ b x z a)
    (he : ¬Attempt.any A (range L) a t b.K z) (ht : t ≤ T)
    (hs : a ≤ s+2*S) (hu : s+H ≤ t)
    (hm : Logic.Table.marked nn T Vₜ s) : U.Cold w δ Yₜ s := by
  have ha : R₁+4*S ≤ a := o.late
  exact h.frame.cold (d := s) (by omega) (fun _ hl hv _ => o.gates _ hl hv)
    (fun _ h₁ h₂ _ => by linarith [h.before_zero o he ht h₁ h₂]) ht hs hu Nat.ModEq.rfl hm

end ValidRun

end Empirical
end Competing
