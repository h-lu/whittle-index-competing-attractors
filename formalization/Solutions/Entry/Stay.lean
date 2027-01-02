module
public import Solutions.Entry.Rest

/-! Control the probability of missing the starting basin at the cutoff on films with no detection. -/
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

local notation "start₀" => fun f => Empirical.FromZero P.U P.w P.δ P.ε P.θ b x f a
local notation "start₁" => fun f => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x f a i j
local notation "clean" => h.Clear a (T₀) b
local notation "pr₀" => Chance.pr (μ) (hit₀)
local notation "pr₁" => Chance.pr (μ) (hit₁)

open Background
variable {N : ℕ}
local notation "J₁" => half P.n
local notation "R₀" => Colony.residue P.n 0
local notation "R₁" => Colony.residue P.n (half P.n)
local notation "prime₁" => Empirical.FromOne P.U P.w P.δ P.ε P.θ b x z a 0 J₁
local notation "last₀" => Relay.extent P.n P.δ
local notation "time₀" => (s₀) - (last₀)
local notation "pad" => (s₀) - W
local notation "B₀" => P.rawError N
local notation "ξ₀" => P.tol N
local notation "end₀" => Chance.shift (time₀) (X)
local notation "trail" => Relay.atTime (Y) (time₀)
local notation "quiet₁" => Small Q b (last₀) B₀ (end₀)
local notation "other₁" => Attempt.any Q (singleton J₁) a (s₀) b.K
local notation "except" => Noise.alarm Q R₁ a (s₀) false b.K z
local notation "record" => fun t => Empirical.point b ((end₀) t)
local notation "error₀" => Innovation.error Q b (end₀)

local notation "endOK" => shelteredEnd h a b z
local notation "rise₀" => Noise.alarm Q R₀ a (s₀) true b.K z
local notation "height₁" => 34/100 ≤ (V₀) t
local notation "last₁" => Relay.Course P.U P.w P.δ β₀ (trail) (last₀)
local notation "solo₁" => Relay.Single P.n (trail) (last₀)
local notation "watch" => Relay.Physical P.U P.w P.δ P.ε P.θ b.alpha (trail) (record) (error₀)

local notation "smallEnd" => fun w => Small Q b (last₀) B₀
  (Chance.shift (time₀) (Empirical.actual Q b x w))
local notation "badEnd" => fun w => ¬ (smallEnd) w
local notation "stay" => fun w => P.near b ρ d (Empirical.actual Q b x w (s₀))
local notation "stopPrice" => P.penalty + 2


def checks (n : ℕ) (d : Bool) : Finset ℕ :=
  if d then {half n} else range (period n)

theorem checks_subset (n : ℕ) (d : Bool) : checks n d ⊆ range (period n) := by
  cases d
  · exact Subset.refl _
  exact singleton_subset_iff.mpr (mem_range.mpr (by have := half_pos n;unfold period;omega))

theorem checks_many (n : ℕ) (d : Bool) : (checks n d).Nonempty := by
  cases d
  · exact nonempty_range_iff.mpr (length_pos n).ne'
  exact singleton_nonempty _

theorem checks_card (n : ℕ) (d : Bool) :
    (checks n d).card = if d then 1 else period n := by cases d <;> simp [checks]

namespace Last
variable (f : Last h a b N ρ)
include f

theorem cost {E : Film (2*P.n) (memory P.n) b.N → Prop}
    (he : (μ).pr (fun z => ¬ E z) ≤ x₀^2) (hy : (μ).pr (badEnd) ≤ x₀^2)
    (hv : ∀ w, (clean) w → E w → ¬ (hit) w → shelteredEnd h a b w → (smallEnd) w → (stay) w) :
    (μ).pr (fun z => ¬(hit) z ∧ ¬ (stay) z) ≤ (stopPrice)*x₀^2 := by
  have hh := h.few_bad f.slice f.scheduled.quota
  have hm := (Chance.either (μ) _ _).trans (add_le_add f.bad hy)
  have hu := (Chance.either (μ) _ _).trans (add_le_add he hm)
  refine le_trans (Chance.cover _ ?_) ((add_le_add hh hu).trans ?_)
  · rintro z ⟨he,hn⟩
    by_contra! hz
    exact hn (hv z hz.1 hz.2.1 he hz.2.2.1 hz.2.2.2)
  unfold penalty
  linarith

theorem returns (hs : Started h a b ρ) (hx : P.near b ρ d x)
    (hy : (μ).pr (badEnd) ≤ x₀^2) :
    (μ).pr (fun z => ¬Attempt.any Q (checks P.n d) a (s₀) b.K z ∧ ¬ (stay) z) ≤
      (stopPrice)*x₀^2 := by
  cases d
  · exact f.cost (hs.zero _ hx) hy (fun _ => f.quiet)
  exact f.cost (hs.one _ hx) hy (fun _ => f.occupied)
end Last

structure Sampled {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (a : ℕ) (b : Budget) (ρ : ℝ) : Prop extends Cut h a b where
  started : Started h a b ρ
  precise : Signal.amplify h.ready.built * P.tol b.N ≤ ρ
  returns : ∀ d x, P.near b ρ d x →
    (reel h.scene.legal b.N (h.endTime a b)).pr (fun z =>
      ¬Attempt.any (P.B.table.make P.ε P.θ) (checks P.n d) a (a+h.duration b) b.K z ∧
      ¬P.near b ρ d (Empirical.actual (P.B.table.make P.ε P.θ) b x z (a+h.duration b))) ≤
        (P.penalty+2)*(Short.unit b.N)^2

theorem Pilot.sampled (h : P.Pilot η r) :
    ∃ (a : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ b in conv, Sampled h a b ρ := by
  obtain ⟨a,ha,hb,hm⟩ := choose_start P
  obtain ⟨ρ,hr,hs⟩ := h.start ha
  obtain ⟨N,hN⟩ := h.last hb hm hr
  refine ⟨a,ρ,hr,?_⟩
  filter_upwards [hs,hN,h.last_small a N ρ,(budgets.grow _).eventually (h.ready.precise hr)]
      with b ht hf hy hp
  exact ⟨hf.toCut,ht,hp,fun _ x hx => hf.returns ht hx (hy hf x)⟩


end Plant
end Calendar
end Competing
