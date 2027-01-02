module
public import Solutions.Balance.Cross
public import Solutions.Balance.Split

/-! Weights of the terminal events from each start. After detection in the quiet basin use the selected comparison law, and after detection on the orbit use the proved descent estimate. -/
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

variable {L : ℝ} {ι : Initial P.d b} {w : Bias P.d}
local notation "loss₀" => Balance.run P.model d (μ) (Balance.trace Q b x)
local notation "A₀" => Balance.multiplier P.model L * (error₁) + K₀ * (fail₀)
local notation "B₁" => fun y => Bias.grid b w (cell b y)
local notation "final₁" => fun z => Empirical.actual Q b x z
  (Balance.endAt (hit₂) (τ₂) (s₀) t₀ z)
local notation "dev₀" => (B₁) x - Chance.E (μ) (fun z => (B₁) ((final₁) z))
local notation "avg₀" => P.model.avg ι
local notation "rate₀" => Balance.rate P.model d

local notation "S₀" => ((s₀:ℕ):ℝ)
local notation "U₀" => ((a+W:ℕ):ℝ)
local notation "ℒ" => 5*(ℓ:ℝ)+2
local notation "unitPrice" => K₀ * (3*ℒ+2+(stopPrice))
local notation "noisePrice" => Balance.multiplier P.model L * (amp₀*P.tolerance+1)
local notation "debt" => (unitPrice)*x₀ + (noisePrice)*δ₀ + (2*K₀)*ν₀

local notation "α₁" => Scale.rare P.δ P.ε
local notation "G₁" => P.near b ρ
local notation "pr₂" => fun l => Chance.pr (μ) (fun z => P.near b ρ l ((final₁) z))

variable {side : Bool} {p δ v : ℝ}
local notation "givenP" => fun (hh : 0 < p₀) => Chance.given hh
local notation "detected" => fun z => Empirical.actual Q b x z ((τ₂) z + t₀)
local notation "tax" => P.toll/b.N + ν₀
local notation "L₀" => (ℓ:ℝ)
local notation "I₁" => Balance.trials L₀ d
local notation "c₀" => Balance.feeCount L₀ (stopPrice)
local notation "goal₀" => Balance.afterProb p side d
local notation "cond₀" => Balance.afterProb p side false
local notation "final₀" => fun (d : Bool) (x : Row (2*P.n) (memory P.n) b.N) z =>
  Empirical.actual Q b x z (Balance.endAt
    (Attempt.any Q (checks P.n d) a (s₀) b.K)
    (Innovation.date Q (checks P.n d) a (s₀) b.K) (s₀) t₀ z)


def Choice {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (b : Budget) (ρ : ℝ) (side : Bool) (p δ : ℝ) :=
  ∀ J : Post P b, J.Valid h.toExperiment P.toll →
    Balance.afterProb p side false - δ ≤ J.μ.pr (J.reaches ρ (!side))

theorem checks_cast (n : ℕ) (d : Bool) :
    ((checks n d).card:ℝ) = Balance.trials (period n) d := by
  rw [checks_card];cases d <;> simp [Balance.trials]

namespace Watch
variable (q : Watch h a b ρ)

include q in
theorem conditional (hc : Choice h b ρ side p δ) (ht : tax ≤ δ) (hd : 0 ≤ δ)
    (hx : P.near b ρ d x) (hh : 0 < p₀) :
    goal₀ - δ ≤ (Chance.given hh).pr (fun z => P.near b ρ (!side) ((detected) z)) := by
  cases d
  · exact hc (q.toCut.trial x) (q.toCut.valid (q.started.zero _ hx))
  cases side
  · exact (show Balance.afterProb p false true - δ ≤ 0 from
      sub_nonpos.mpr hd).trans (Chance.pos _ _)
  have hj : J₁ < ℓ := by have := half_pos P.n;unfold period;omega
  exact (sub_le_sub le_rfl ht).trans (q.toCut.descent (x := x) (i := 0) hj
    (q.started.one _ hx) q.precise)

include q

theorem chance (hc : Choice h b ρ side p δ) (ht : tax ≤ δ) (hd : 0 ≤ δ)
    (he : c₀*x₀ + L₀*δ ≤ ε) (hx : P.near b ρ d x) :
    Balance.floorPr L₀ p x₀ ε side d ≤ (pr₂) (!side) := by
  have hh : 0 < p₀ := q.toCut.positive (checks_subset P.n d) (checks_many P.n d)
  have hl : (1:ℝ) ≤ ℓ := by exact_mod_cast length_pos P.n
  have hs := q.slice.below (checks_subset P.n d)
  have hu := q.slice.above (checks_subset P.n d)
  rw [checks_cast] at hs hu
  exact Balance.floor_on_film («G» := P.near b ρ) (Z := Empirical.actual Q b x)
    («τ» := τ₂) (t := s₀) (l := t₀) hl (Short.unit_pos b.N_pos).le hd he hh
      (q.conditional hc ht hd hx hh) hs hu (q.returns _ _ hx)
end Watch

end Plant
end Calendar
end Competing
