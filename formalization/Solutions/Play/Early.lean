module
public import Solutions.Play.Resolve

/-! Uniform finite trial count for any prescribed failure probability. The event is measured before the later change of law. -/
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

open Innovation Memory.Calibration Colony
namespace Plant
variable {P : Plant S} {η r : ℝ} {b : Budget}
local notation "Q" => P.B.table.make P.ε P.θ
local notation "PopRow" => Row (2*P.n) (memory P.n) b.N
local notation "ℓ" => period P.n

open Filter Topology Real
variable {Ω : Type} {μ : Chance Ω} {T i j k t a n : ℕ} {c u A B D F R Λ ρ α : ℝ}
  {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N} {z : ℕ → Row (2*P.n) (memory P.n) b.N}
  {d : Bool}

local notation "r₀" => S.program.exponent
local notation "k₀" => P.ticks b.N
local notation "n₀" => P.count b.N
local notation "m₀" => P.last b.N
local notation "t₀" => P.date b.N
local notation "t₁" => P.duration b.N
local notation "j₀" => Timing.reveal r₀ k₀
local notation "l₀" => Timing.finish r₀ k₀
local notation "u₀" => P.stop b.N
local notation "β₀" => P.A.β b.alpha
local notation "ξ₀" => P.model.ξ b.alpha
local notation "I₀" => P.load b.alpha
local notation "δ₀" => P.rawError b.N
local notation "η₀" => P.tol b.N
local notation "Y" => P.input b z
local notation "M₁" => P.multiplier
local notation "W" => P.signal b z
local notation "F₁" => P.finalRow b z
local notation "Z" => P.sample b z
local notation "e₀" => Innovation.error Q b z
local notation "V₀" => fun t => Empirical.point b (z t)
local notation "amp" => Timing.amp b.N n₀
local notation "sd" => Timing.σ b.N
local notation "sp" => Timing.spread b.N n₀
local notation "cap" => P.rate*η₀
local notation "stage₀" => (stage b.N:ℝ)+3

local notation "h₀" => P.limit n
local notation "fuel" => P.strength α
local notation "threshold" => P.cost α
local notation "ok" => P.success b α n
local notation "radius" => P.gain α b.N
local notation "stepv" => fun (B : ℝ) => B*Timing.root k₀*sp
local notation "adv" => |F₁ n₀ d| - |F₁ n₀ (!d)|

variable {h : P.Experiment η r} {ε : ℝ}
local notation "day" => Law h.scene.legal b μ t₁ X
local notation "pts" => fun u => X u
local notation "err" => fun w => Innovation.error Q b (X w)
local notation "won" => fun w => P.success b α n (X w)
local notation "act" => fun w => P.racing b (X w)
local notation "land" => fun w => P.landed b ρ d (X w)
local notation "normal₀" => fun w => P.sample b (X w)
local notation "conv" => budgets P.model.J.closed


structure Early {P : Plant S} {η r : ℝ} (h : P.Experiment η r)
    (b : Budget) (α : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  trials : ∀ {Ω : Type} {μ : Chance Ω} {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N},
    Law h.scene.legal b μ (P.duration b.N) X →
      μ.pr (fun w => ¬P.success b α n (X w)) ≤ ε
  time : P.limit n ≤ P.ticks b.N

theorem Early.known (he : Early h b α n ε) :
    Chance.Known X (k₀*ℓ) (won) := Trials.known_success he.time

theorem Early.tilted (he : Early h b α n ε) (hx : day)
    {v : ℕ → ℝ} (hc : Margin h.scene.legal c) (hv : ∀ i, |v i / √b.N| ≤ c)
    (ht : k₀*ℓ ≤ t₁) (hz : ∀ i, i < k₀*ℓ → v i = 0) :
    (tilt hx hc hv).law.pr (fun w => ¬(won) w) ≤ ε := by
  rw [Chance.pr,prior hx hc hv ht hz (by
    intro z w hh
    exact congrArg (fun t => Chance.ind (¬t)) (he.known z w hh))]
  exact he.trials hx

theorem Experiment.early (h : P.Experiment η r) (he : 0 < ε) :
    ∃ α : ℝ, 1 ≤ α ∧ ∃ n, ∀ᶠ b in conv, Early h b α n ε := by
  obtain ⟨c,hp,hc⟩ := room h.scene.legal
  obtain ⟨α,ha,hl,hu⟩ := Trials.radius (2*P.n) (memory P.n) (ℓ) he
  obtain ⟨n,hn⟩ := Trials.tries (ℓ) hp (P.cost α) he
  have ht := sd_zero.const_mul (P.cost α)
  rw [mul_zero] at ht
  have hg := budgets.grow P.model.J.closed
  refine ⟨α,ha,n,?_⟩
  filter_upwards [h.ready.scheduled,hg.eventually (ht.eventually (ge_mem_nhds hp)),
    hg.eventually (P.ticks_grow.eventually (eventually_ge_atTop (P.limit n)))] with b hs hv hw
  have hv' : P.cost α / √b.N ≤ c := by rw [div_eq_mul_inv];exact hv
  refine ⟨?_,hw⟩
  intro Ω μ X hx
  exact (Trials.failure hx hs.enough (a := Relay.startBy P.δ) (n := n)
    hw hc hp (h.ready.cost_pos ha) hv' (zero_lt_one.trans_le ha) hl).trans
    (by linarith only [hu,hn])

end Plant
end Calendar
end Competing
