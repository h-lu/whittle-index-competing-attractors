module
public import Solutions.Balance.Return
public import Solutions.Balance.Total

/-! Take a common preparation date and radius. For the expected cost, use the last reset interval before each period and the subsequent period's innovations. -/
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
local notation "time₀" => u - (last₀)
local notation "pad" => u - W
local notation "B₀" => P.rawError b.N
local notation "ξ₀" => P.tol b.N
local notation "end₀" => Chance.shift (time₀) (X)
local notation "trail" => Relay.atTime (Y) (time₀)
local notation "quiet₁" => Small Q b (last₀) B₀ (end₀)
local notation "other₁" => Attempt.any Q (singleton J₁) a (s₀) b.K
local notation "except" => Noise.alarm Q R₁ a (s₀) false b.K z
local notation "record" => fun t => Empirical.point b ((end₀) t)
local notation "error₀" => Innovation.error Q b (end₀)

local notation "endOK" => shelteredAt (n := P.n) (Q) (P.δ:ℝ) (P.ε:ℝ) u z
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

local notation "amp₀" => Signal.amplify h.ready.built
local notation "work₀" => amp₀ * P.tol b.N
local notation "limit₀" => P.duration b.N
local notation "hit₂" => Attempt.any Q (checks P.n d) a (s₀) b.K
local notation "τ₂" => Innovation.date Q (checks P.n d) a (s₀) b.K

local notation "ν₀" => P.discarded b.N
local notation "next₁" => fun w => Small Q b ℓ δ₀
  (Chance.shift u (Empirical.actual Q b x w))
local notation "at₁" => fun w => P.near b (work₀) d (Empirical.actual Q b x w u)
local notation "error₁" => work₀ + δ₀
local notation "p₀" => Chance.pr (μ) (hit₂)
local notation "fail₀" => p₀ + ((stopPrice)*x₀^2 + ν₀) + ν₀
local notation "bad₀" => fun w => ¬ (at₁) w ∨ ¬ (next₁) w
local notation "K₀" => P.model.K
local notation "fee₀" => Timing.fee K b.N


structure Watch {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (a : ℕ) (b : Budget) (ρ : ℝ) : Prop extends Sampled h a b ρ where
  observe : Last h a b b.N (Signal.amplify h.ready.built * P.tol b.N)
  extent : Relay.extent P.n P.δ ≤ P.duration b.N

theorem duration_ge (P : Plant S) (N : ℕ) :
    P.ticks N ≤ P.duration N ∧ period P.n ≤ P.duration N := by
  have hp := length_pos P.n
  unfold duration last Timing.horizon
  exact ⟨le_trans (by omega) (Nat.le_mul_of_pos_right _ hp),Nat.le_mul_of_pos_left _ (by omega)⟩

theorem Pilot.watch (h : P.Pilot η r) :
    ∃ (a : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ b in conv, Watch h a b ρ := by
  obtain ⟨a,ha,hb,hm⟩ := choose_start P
  obtain ⟨ρ,hr,hs⟩ := h.start ha
  obtain ⟨N,hN⟩ := h.last hb hm hr
  refine ⟨a,ρ,hr,?_⟩
  filter_upwards [hs,hN,h.last_small a N ρ,(budgets.grow _).eventually (h.ready.precise hr),
    (budgets.grow _).eventually h.ready.mild,
    (budgets.grow _).eventually (P.ticks_grow.eventually (eventually_ge_atTop (last₀)))]
      with b ht hf hy hp hh hu
  exact ⟨⟨hf.toCut,ht,hp,fun _ x hx => hf.returns ht hx (hy hf x)⟩,
    ⟨hf.toCut,hm,hf.far,hh,le_rfl⟩,hu.trans (duration_ge ..).1⟩

theorem discarded_nonneg (P : Plant S) (N : ℕ) : 0 ≤ P.discarded N := by
  unfold discarded Innovation.tail
  have := Concentration.bound_pos (size_pos (2*P.n) (memory P.n))
  positivity

namespace Watch
variable (q : Watch h a b ρ)
include q

theorem innovation (hs : s+t ≤ T₀) (ht : t ≤ t₁) :
    (μ).pr (fun z => ¬Small Q b t δ₀ (Chance.shift s (Empirical.actual Q b x z))) ≤ ν₀ := by
  have hv := (deterministic_shift (initial h.scene.legal x) hs).small q.scheduled.quiet.pos.le
  exact hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (div_nonneg (Concentration.bound_pos (size_pos ..)).le (exp_pos _).le))

theorem suspect (hx : P.near b ρ d x) (hu : a+W ≤ u) (ht : u+ℓ ≤ s₀)
    (hm : u ≡ 0 [MOD ℓ]) : (μ).pr (bad₀) ≤ fail₀ := by
  have f : Interior h a b u := ⟨q.observe,hu,(Nat.le_add_right ..).trans ht,hm⟩
  have hz := q.innovation (x := x) (f.add.le.trans f.film.le) q.extent
  exact (Chance.either _ _ _).trans (add_le_add (f.shield hx q.started hz)
    (q.innovation (ht.trans q.observe.end_lt.le) (duration_ge ..).2))

theorem interior (hu : a+W ≤ u) (ht : u+ℓ ≤ s₀)
    (hm : u ≡ 0 [MOD ℓ]) : Interior h a b u :=
  ⟨q.observe,hu,(Nat.le_add_right ..).trans ht,hm⟩

theorem size : 0 ≤ work₀ := mul_nonneg (Signal.amplify_nonneg _)
  (mul_nonneg (zero_le_one.trans P.tolerance_one) q.scheduled.quiet.pos.le)

theorem regular : 0 ≤ error₁ := add_nonneg q.size q.scheduled.quiet.pos.le

end Watch

end Plant
end Calendar
end Competing
