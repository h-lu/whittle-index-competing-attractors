module
public import Solutions.Entry.Cut

/-! The first isolated crossing on a prepared film gives the prescribed launch history for both initial basins. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace Competing
open Memory

open Candidate

namespace Calendar
open Assembly
variable {I : Type} [Fintype I] {S : Spec I}
open Innovation Memory.Calibration Colony Island Attempt Attempt.Short
open Filter Topology Real
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget} {h : P.Pilot η r}
variable {a i j k l s t u T : ℕ} {F : Finset ℕ} {d : Bool}
  {x : Row (2*P.n) (memory P.n) b.N}
  {z : Film (2*P.n) (memory P.n) b.N}
  {c C D K ρ ε : ℝ}

local notation "Q" => P.B.table.make P.ε P.θ
local notation "PopRow" => Row (2*P.n) (memory P.n) b.N
local notation "Stock" => Film (2*P.n) (memory P.n) b.N
local notation "ℓ" => period P.n
local notation "σ₀" => span P.n
local notation "α₀" => Empirical.start P.n
local notation "j₀" => rounds P.w
local notation "δ₀" => P.rawError b.N
local notation "β₀" => P.A.β b.alpha
local notation "r₀" => S.program.exponent
local notation "t₀" => P.date b.N
local notation "t₁" => P.duration b.N
local notation "k₀" => P.ticks b.N
local notation "m₀" => P.last b.N
local notation "W" => raw P.n P.δ P.ε b.N
local notation "G" => Scale.guard P.δ P.ε b.N
local notation "H" => h.duration b
local notation "s₀" => a+h.duration b
local notation "T₀" => h.endTime a b
local notation "μ" => reel h.scene.legal b.N (T₀)
local notation "x₀" => Short.unit b.N
local notation "X" => Empirical.actual Q b x z
local notation "Y" => Empirical.y Q b x z
local notation "V₀" => Empirical.v Q b x z
local notation "hit" => Attempt.any Q F a (s₀) b.K
local notation "τ" => Innovation.date Q F a (s₀) b.K
local notation "run₀" => Empirical.FromZero P.U P.w P.δ P.ε P.θ b x z a
local notation "run₁" => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a i j
local notation "later" => Innovation.after Q b x (τ)
local notation "conv" => budgets P.model.J.closed

local notation "hit₀" => Attempt.any Q (range ℓ) a (s₀) b.K
local notation "hit₁" => Attempt.any Q (singleton j) a (s₀) b.K
local notation "τ₀" => Innovation.date Q (range ℓ) a (s₀) b.K
local notation "τ₁" => Innovation.date Q (singleton j) a (s₀) b.K
local notation "X₀" => Innovation.after Q b x (τ₀)
local notation "X₁" => Innovation.after Q b x (τ₁)
local notation "clip₀" => Chance.shift t (X)
local notation "quiet₀" => Small Q b t₁ δ₀
local notation "clear₀" => h.Clear a (T₀) b z
local notation "near₀" => Signal.amplify h.ready.built * P.tol b.N ≤ ρ

namespace Cut
variable (q : Cut h a b)
include q

theorem solo (hz : clear₀) (hx : run₀) (ht : t < s₀)
    (he : Empirical.Spot Q (range ℓ) a b.K i t z)
    (hs : (quiet₀) (clip₀)) : P.racing b (clip₀) := by
  have hd := hz.edges _ (mem_range.mp he.phase) t ht he.first
  have hl : t+W ≤ T₀ := Nat.add_le_add_right ht.le _
  obtain ⟨hu,hv⟩ := hz.valid.solo hx q.slice.start hz.resets he hd.2 hd.1 hl q.guard
  have hp := h.ready.path (clip₀)
  have hy := shift_input (P := P) (b := b) x z t
  rw [hy] at hp
  have ha : Logic.Table.readyAt P.n j₀ α₀ ≤ t := by
    exact (Nat.le_add_right ..).trans (hx.late.trans he.first.1)
  have hh : σ₀ < W := by have := q.guard;have := span_pos P.n;omega
  refine ⟨?_,hs⟩
  rw [live,hy]
  exact q.scheduled.quiet.race hp hs (hz.valid.frame (x := x)) ha
    ((Nat.add_le_add_left q.space _).trans hl) h.ready.small hu hv hh q.scheduled.start

theorem race (hz : clear₀) (hx : run₀) (he : (hit₀) z)
    (hs : (quiet₀) ((X₀) z)) : P.racing b ((X₀) z) := by
  obtain ⟨ht,i,hi⟩ := date_spec he
  exact q.solo hz hx ht hi hs

theorem rival (hz : clear₀) (hx : run₁) (ht : t < s₀)
    (he : Empirical.Spot Q (singleton j) a b.K j t z)
    (hs : (quiet₀) (clip₀)) (hf : near₀) : P.landed b ρ false (clip₀) := by
  have hd := hz.edges _ hx.opposite t ht he.first
  have hl : t+W ≤ T₀ := Nat.add_le_add_right ht.le _
  have hn : ¬Noise.alarm Q (Colony.residue P.n i) a t true b.K z := by
    rintro ⟨l,ha,he,hu⟩
    exact hz.holds _ hx.primary ⟨l,ha,he.trans ht,hu⟩
  have hu := hz.valid.rival hx q.slice.start hz.resets he.first hn hd.2 hd.1 hl q.guard
  have hp := h.ready.path (clip₀)
  have hy := shift_input (P := P) (b := b) x z t
  rw [hy] at hp
  have ha : Logic.Table.readyAt P.n j₀ α₀ ≤ t := by
    exact (Nat.le_add_right ..).trans (hx.late.trans he.first.1)
  have hc := q.scheduled.quiet.course hp hs (hz.valid.frame (x := x)) ha
    ((Nat.add_le_add_left q.space _).trans hl) h.ready.small hu.toLaunch
  refine q.scheduled.rival (s := t) hu hy ?_ hf hs
  rw [hy];exact hc

theorem returns (hz : clear₀) (hx : run₁) (he : (hit₁) z)
    (hs : (quiet₀) ((X₁) z)) (hf : near₀) : P.landed b ρ false ((X₁) z) := by
  obtain ⟨ht,i',hi⟩ := date_spec he
  have := mem_singleton.mp hi.phase
  subst i'
  exact q.rival hz hx ht hi hs hf
end Cut

end Plant
end Calendar
end Competing
