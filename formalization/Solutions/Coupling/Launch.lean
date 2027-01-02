module
public import Solutions.Coupling.Keep

/-! A common post-crossing history for the two basins. The bounds hold over forty complete word memories and are unconditional path implications. -/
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


structure Launch (U : Logic.Table I) (w δ : ℚ) (v y : ℕ → ℝ) (t : ℕ) : Prop where
  level : ∀ u, t ≤ u → u ≤ t+40*Calendar.span U.circuit.n →
    u ≡ t [MOD period U.circuit.n] → v u ∈ Set.Icc (63/100:ℝ) (67/100)
  cold : ∀ s, t ≤ s → s ≤ t+40*Calendar.span U.circuit.n →
    s ≡ t [MOD period U.circuit.n] → U.Cold w δ y s
  other : ∀ u, t ≤ u → u ≤ t+40*Calendar.span U.circuit.n →
    ¬u ≡ t [MOD half U.circuit.n] → v u = 0

structure Rival (U : Logic.Table I) (w δ : ℚ) (v y : ℕ → ℝ) (t : ℕ) : Prop
    extends Launch U w δ v y t where
  lit : ∀ u, t ≤ u → u ≤ t+40*Calendar.span U.circuit.n →
    u ≡ t+half U.circuit.n [MOD period U.circuit.n] → 99/100 ≤ v u
  hold : ∀ s, t ≤ s → s ≤ t+40*Calendar.span U.circuit.n →
    s ≡ t+half U.circuit.n [MOD period U.circuit.n] → U.Steady w δ y s

namespace ValidRun
variable (h : ValidRun U w δ ε θ κ η b T z)
include h

theorem launch (ha : prepared nn J a) (ht : a ≤ t) (hb : t+50*S ≤ T) (hr : R t)
    (hx : rise (X t) b.K) (hv : ∀ u, a ≤ u+2*S → u < t → R u → Vₜ u ≤ 66/100)
    (hp : ∀ s, a ≤ s+2*S → s+H ≤ a → R s → U.Cold w δ Yₜ s) :
    Launch U w δ Vₜ Yₜ t := by
  have hl : H < S := by unfold Calendar.span period;have := half_pos nn;omega
  have hh : R₁+4*S ≤ a := ha
  refine ⟨fun _ h₁ h₂ he =>
    h.ascent ha ht (by omega) hr hx hv (by omega) (by omega) (by omega) (he.trans hr),
    fun _ h₁ h₂ he => h.hush ha ht (by omega) hr hx hv hp (by omega) (by omega)
      (by omega) (by omega) (he.trans hr),?_⟩
  intro u h₁ h₂ hn
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := preceding (by omega : S ≤ u) t
  have he := h.ascent ha ht (by omega) hr hx hv (by omega) (by omega) (by omega) (hr₃.trans hr)
  unfold Logic.Table.readyAt at hh
  exact (h.track (x := x)).silence h.stable h.fit.built.safe h.narrow
    (by change start nn + Calendar.after nn (Calendar.count nn) J ≤ u;omega)
    (by omega) (by omega) (by omega) (by omega) (show 2/100 ≤ Vₜ r by linarith [he.1])
    (fun hu => hn (hu.trans (shrink hr₃)))

theorem solo (o : FromZero U w δ ε θ b x z a) {g : ℕ}
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (he : Spot A (range L) a b.K d t z)
    (hz : Attempt.flank A d t l D z) (hs : a+l ≤ t) (ht : t+l ≤ T)
    (hl : 2*g+60*S ≤ l) :
    Launch U w δ Vₜ Yₜ t ∧ ∀ u, t ≤ u → u < t+l → ¬u ≡ t [MOD L] → Vₜ u = 0 :=
  ⟨h.launch o.late he.first.1 (by omega) he.first.2.1
      (h.winner o ha hv he hz hs ht (by omega))
      (fun _ hu hh _ => h.before_zero o he.none (by omega) hu hh) (fun _ hi hj _ => o.gates _ hi hj),
    fun _ hu hh hr => h.alone o ha hv he hz hs ht (by omega) (by omega) hh
      (fun he' => hr (he'.trans he.first.2.1.symm))⟩

theorem rival (o : FromOne U w δ ε θ b x z a d r) {g : ℕ}
    (ha : warm nn ≤ a) (hv : Attempt.resets A a T g b.K z)
    (he : Attempt.first A r a false b.K t z)
    (hn : ¬Noise.alarm A R a t true b.K z)
    (hz : Attempt.flank A r t l D z) (hs : a+l ≤ t) (ht : t+l ≤ T)
    (hl : 2*g+60*S ≤ l) : Rival U w δ Vₜ Yₜ t := by
  have hh : H < S := by unfold Calendar.span period;have := half_pos nn;omega
  have hx := h.challenge o (by omega) hn he
  have hp := h.prior o (by omega) hn he.2.2.2
  have hr : t+H ≡ d [MOD L] := by
    have hh' := (he.2.1.trans o.pair).add_right H
    rw [Nat.add_assoc,show H+H=L by unfold period;omega] at hh'
    exact hh'.trans (by simp [Nat.ModEq])
  have hy (u : ℕ) := h.keep (u := u) o ha hv he hn hz hs ht (by omega)
  have he' : R₁+4*S ≤ a := o.late
  refine ⟨h.launch o.late he.1 (by omega) he.2.1 hx (fun _ h₁ h₂ => (hp _ h₁ h₂).2)
      (fun _ h₁ h₂ => (o.gates _ h₁ h₂).2),?_,?_⟩
  · intro u h₁ h₂ hu
    exact h.close_full (o.late.early.trans (by omega)) (by omega)
      ((hy (u := u) (by omega) (by omega) (by omega) (hu.trans hr)).2 (by omega))
  intro s h₁ h₂ hu
  refine h.frame.steady (by omega) o.pair (fun _ hi hj => (o.gates _ hi hj).1)
    (fun _ hi hj => (o.gates _ hi hj).2) ?_ ?_ (by omega : s+H ≤ T) (by omega) le_rfl (hu.trans hr)
  · intro u h₃ h₄ hd
    linarith [(hy (u := u) (by omega) (by omega) h₃ hd).1]
  exact fun _ h₃ h₄ hd => h.stays o.late he.1 (by omega) he.2.1 hx (fun _ h₅ h₆ => (hp _ h₅ h₆).2)
    h₃ (by omega) (by omega) hd

end ValidRun

end Empirical
end Competing
