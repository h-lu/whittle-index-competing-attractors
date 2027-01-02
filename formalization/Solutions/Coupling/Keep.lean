module
public import Solutions.Coupling.Ascent

/-! The primary is full for a whole memory before and after the rising opposite. The argument uses its own coin rows only for the endpoint, with the order comparison proved pathwise. -/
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

theorem close_full (ht : start nn ≤ t) (hu : t ≤ T) (hv : cap A (X t) ≤ -Yₜ t) :
    99/100 ≤ Vₜ t := by
  have hw := (abs_le.mp (h.cap_close (x := x) ht hu)).1
  have he : 99/100 ≤ -Yₜ t := by
    linarith [h.fit.small,h.fit.built.valid.delta.2]
  exact le_min (by norm_num) (le_max_of_le_left he)

theorem full_return (o : FromOne U w δ ε θ b x z a d r)
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (hs : a ≤ s) (he : ¬Noise.alarm A R a (s+g) true b.K z)
    (hz : ∀ j, s ≤ j → j ≤ u → R j → |Z A z j| ≤ D/100)
    (hu : s+g ≤ u) (ht : u < T) (hd : R u)
    (hp : ∀ j, a ≤ j+2*S → j < u → R j → 1/5 ≤ Vₜ j)
    (hw : ∀ j, a ≤ j+2*S → j < u → R₂ j → Vₜ j ≤ 7/10) :
    cap A (X u) ≤ -Yₜ u := by
  exact h.at_full o.late.early (by omega) ht.le hd
    (h.return_endpoint ha o.primary hs hv he hz hu ht hd)
    ((h.aligned_pair o hp hw (by omega) ht.le).1 hd)

theorem keep (o : FromOne U w δ ε θ b x z a d r)
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (he : Attempt.first A r a false b.K t z)
    (hn : ¬Noise.alarm A R a t true b.K z)
    (hz : Attempt.flank A r t l D z) (hs : a+l ≤ t) (ht : t+l ≤ T)
    (hl : g ≤ l) (hu : u ≤ t+90*S) (hu' : u < t+l)
    (hf : a ≤ u+2*S) (hd : R u) :
    34/100 ≤ Vₜ u ∧ (t+g ≤ u+l → cap A (X u) ≤ -Yₜ u) := by
  have hp := h.prior o (by omega) hn he.2.2.2
  have hw := h.challenge o (by omega) hn he
  have hb (j) (h₁ : a ≤ j+2*S) (h₂ : j ≤ t+90*S) (h₃ : j < t+l) (hr : R₂ j) :
      Vₜ j ≤ 7/10 :=
    h.stays o.late he.1 (by omega) he.2.1 hw (fun _ h₄ h₅ => (hp _ h₄ h₅).2)
      h₁ (by omega) (by omega) hr
  have hne (j) (hd : R j) : ¬ R₂ j := by
    intro hr
    have he' := hd.symm.trans (hr.trans o.pair)
    have hmod : 0 ≡ H [MOD L] := Nat.ModEq.add_left_cancel' d (by rw [add_zero];exact he')
    exact (half_pos nn).ne (hmod.eq_of_lt_of_lt (length_pos nn) (by
      have := half_pos nn;unfold period;omega))
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hl' (hu'' : t+g ≤ u+l) : cap A (X u) ≤ -Yₜ u := by
      refine h.full_return o ha hv (show a ≤ t-l by omega) ?_ ?_ (by omega) (by omega) hd ?_ ?_
      · rintro ⟨j,h₁,h₂,h₃,h₄⟩
        exact hn ⟨j,h₁,by omega,h₃,h₄⟩
      · exact fun j h₁ h₂ hr => (hz j (by omega) (by omega) (hne j hr)).le
      · intro j h₁ h₂ hr
        linarith [(ih j h₂ (by omega) (by omega) h₁ hr).1]
      exact fun j h₁ h₂ => hb j h₁ (by omega) (by omega)
    refine ⟨?_,hl'⟩
    rcases lt_or_ge u t with hh|hh
    · exact (hp _ hf hh).1 hd
    have hh' := h.close_full (o.late.early.trans (he.1.trans hh)) (by omega) (hl' (by omega))
    linarith

end ValidRun

end Empirical
end Competing
