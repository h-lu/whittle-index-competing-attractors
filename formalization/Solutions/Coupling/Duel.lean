module
public import Solutions.Coupling.Channel
public import Solutions.Attempt.Slice

/-! At every date up to and including the first isolated test event the two designated prefixes agree exactly. Strict bounds apply at every preceding date. -/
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

omit h in
theorem same_alarm (ht : 0 < t) (he : (high (X t)).card = (high (Y t)).card) :
    Noise.boundary init b.K (X t) ↔ Noise.boundary init b.K (Y t) := by
  have hc : Common (X t) (Y t) := common ht
  unfold Noise.boundary rise fall
  rw [he,hc.labels]

theorem prior (o : FromOne U w δ ε θ b x z a d r) (ht : t ≤ T)
    (h₁ : ¬Noise.alarm A R a t true b.K z) (h₂ : ¬Noise.alarm A R₂ a t false b.K z) :
    ∀ u, a ≤ u+2*S → u < t →
      (R u → 34/100 ≤ Vₜ u) ∧ (R₂ u → Vₜ u ≤ 66/100) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hl
    rcases lt_or_ge u a with ha|ha
    · exact ⟨o.lit u hu ha,fun he => by rw [o.empty u hu ha he];norm_num⟩
    have he := h.aligned_pair o (t := u)
      (fun j hj hu' hr => by linarith [(ih j hu' hj (hu'.trans hl)).1 hr])
      (fun j hj hu' hr => by linarith [(ih j hu' hj (hu'.trans hl)).2 hr]) ha (by omega)
    have hs := o.late.early.trans ha
    have hm := h.near_rise (x := x) hs (by omega)
    have hp : 0 < u := by unfold start at hs;omega
    exact ⟨fun hr => hm.2.2 (fun hx => h₁ ⟨u,ha,hl,hr,(same_alarm hp (he.1 hr)).mp hx⟩),
      fun hr => hm.2.1 (fun hx => h₂ ⟨u,ha,hl,hr,(same_alarm hp (he.2 hr)).mp hx⟩)⟩

theorem duel (o : FromOne U w δ ε θ b x z a d r) (ha : a ≤ t) (ht : t ≤ T)
    (h₁ : ¬Noise.alarm A R a t true b.K z) (h₂ : ¬Noise.alarm A R₂ a t false b.K z) :
    (R t → (high (X t)).card = (high (Y₁ t)).card) ∧
    (R₂ t → (high (X t)).card = (high (Y₀ t)).card) := by
  have hp := h.prior o ht h₁ h₂
  exact h.aligned_pair o (fun u hu hl hr => by linarith [(hp u hu hl).1 hr])
    (fun u hu hl hr => by linarith [(hp u hu hl).2 hr]) ha ht

theorem challenge (o : FromOne U w δ ε θ b x z a d r) (ht : t ≤ T)
    (h₁ : ¬Noise.alarm A R a t true b.K z)
    (he : Attempt.first A r a false b.K t z) : rise (X t) b.K := by
  have hp := o.late.early.trans he.1
  exact (same_alarm (by unfold start at hp;omega)
    ((h.duel o he.1 ht h₁ he.2.2.2).2 he.2.1)).mpr he.2.2.1

theorem locked (o : FromOne U w δ ε θ b x z a d r) (ht : t ≤ T)
    (h₁ : ¬Noise.alarm A R a t true b.K z) (h₂ : ¬Noise.alarm A R₂ a t false b.K z)
    (hs : a ≤ s+2*S) (hu : s+H ≤ t) (hd : R s) : U.Steady w δ Yₜ s := by
  have hp := h.prior o ht h₁ h₂
  have hl : R₁+4*S ≤ a := o.late
  exact h.frame.steady (by omega) o.pair (fun _ h₁ h₂ => (o.gates _ h₁ h₂).1)
    (fun _ h₁ h₂ => (o.gates _ h₁ h₂).2)
    (fun u hu hl hr => by linarith [(hp u hu hl).1 hr])
    (fun u hu hl hr => by linarith [(hp u hu hl).2 hr]) ht hs hu hd

end ValidRun

end Empirical
end Competing
