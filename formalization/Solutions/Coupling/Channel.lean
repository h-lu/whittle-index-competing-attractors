module
public import Solutions.Coupling.Starts

/-! Exact equality with the relevant isolated experiment, conditional on the marker histories up to but excluding the date under comparison. -/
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

theorem low_line (ha : prepared nn J a)
    (hp : ∀ s, a ≤ s+2*S → s+H ≤ a → R s → U.Cold w δ Yₜ s)
    (hv : ∀ u, a ≤ u+2*S → u < t → R u → Vₜ u ≤ 7/10)
    (ht : a ≤ t) (hu : t ≤ T) (hr : R t) (hf : focused nn Vₜ t) :
    noEffect (b := b) B₁ X b.K t := by
  have hl : L+H ≤ S ∧ H ≤ L := by unfold Calendar.span period;omega
  unfold prepared at ha
  have he : t-L ≡ t [MOD L] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show t-(t-L) = L by omega])
  exact h.clear (by omega) hu hf fun hm => Or.inl
    (h.frame.cold (by omega) hp hv hu (by omega) (by omega) (he.trans hr) hm)

theorem high_line (o : FromOne U w δ ε θ b x z a d r)
    (hv : ∀ u, a ≤ u+2*S → u < t → R u → 1/5 ≤ Vₜ u)
    (hw : ∀ u, a ≤ u+2*S → u < t → R₂ u → Vₜ u ≤ 7/10)
    (ht : a ≤ t) (hu : t ≤ T) (hr : R t) (hf : focused nn Vₜ t) :
    noEffect (b := b) B₁ X b.K t := by
  have hl : L+H ≤ S ∧ H ≤ L := by unfold Calendar.span period;omega
  have ha : R₁+4*S ≤ a := o.late
  have he : t-L ≡ t [MOD L] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [show t-(t-L) = L by omega])
  exact h.clear (by omega) hu hf fun _ => Or.inr
    (h.frame.steady (by omega) o.pair (fun _ hl hu => (o.gates _ hl hu).1)
      (fun _ hl hu => (o.gates _ hl hu).2) hv hw hu (by omega) (by omega) (he.trans hr))

theorem around (ha : prepared nn J a)
    (hv : ∀ u, a ≤ u+2*S → u < t → R u → 1/5 ≤ Vₜ u)
    (ht : a ≤ t) (hu : t ≤ T) (hr : t ≡ d [MOD H]) :
    focused nn Vₜ t := by
  unfold prepared at ha
  obtain ⟨u,h₁,h₂,he⟩ := preceding (by omega : S ≤ t) d
  exact h.shadow (by omega) hu (by omega) (by omega) (by omega)
    (show 2/100 ≤ Vₜ u by linarith [hv u (by omega) h₂ he]) (hr.trans (shrink he).symm)

theorem aligned_pair (o : FromOne U w δ ε θ b x z a d r)
    (hv : ∀ u, a ≤ u+2*S → u < t → R u → 1/5 ≤ Vₜ u)
    (hw : ∀ u, a ≤ u+2*S → u < t → R₂ u → Vₜ u ≤ 7/10)
    (ht : a ≤ t) (hu : t ≤ T) :
    (R t → (high (X t)).card = (high (Y₁ t)).card) ∧
    (R₂ t → (high (X t)).card = (high (Y₀ t)).card) := by
  have hf (u) (h₁ : a ≤ u) (h₂ : u ≤ t) (he : u ≡ d [MOD H]) : focused nn Vₜ u :=
    h.around o.late (fun _ hl h' => hv _ hl (h'.trans_le h₂)) h₁ (by omega) he
  constructor
  · intro hr
    refine h.propagate o.late.early le_rfl ht hr ?_ (fun _ => sync_first o.late.early o.filled)
    intro u hl hh hd
    have hm := hf u hl hh (shrink hd)
    exact ⟨hm,h.high_line o (fun _ h₁ h₂ => hv _ h₁ (h₂.trans_le hh))
      (fun _ h₁ h₂ => hw _ h₁ (h₂.trans_le hh)) hl (by omega) hd hm⟩
  intro hr
  refine h.propagate o.late.early le_rfl ht hr ?_ (fun _ => sync_first o.late.early
    (fun u hl hh hr => zero h.fit.legal (o.empty u (by rw [twice];omega) hh hr)))
  intro u hl hh hd
  have hm := hf u hl hh ((shrink (hd.trans o.pair)).trans (by simp [Nat.ModEq]))
  exact ⟨hm,h.low_line o.late (fun _ h₁ h₂ => (o.gates _ h₁ h₂).2)
    (fun _ h₁ h₂ => hw _ h₁ (h₂.trans_le hh)) hl (by omega) hd hm⟩

end ValidRun

end Empirical
end Competing
