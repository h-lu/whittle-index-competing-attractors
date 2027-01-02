module
public import Solutions.Balance.Apply
public import Solutions.Balance.Scale

/-! Uniform control on the scale of each selection probability floor. Center the actual hard-budget Poisson equation at the correct deterministic period cost. -/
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


theorem Cut.detection (q : Cut h a b) (hf : F ⊆ range ℓ) :
    (μ).pr (hit) ≤ ℒ*x₀ := by
  have hu : (F.card:ℝ) ≤ ℓ := by exact_mod_cast ((card_le_card hf).trans_eq (card_range _))
  exact Balance.detection (Short.unit_pos b.N_pos).le (unit_le b.N_pos)
    (Nat.cast_nonneg _) hu (q.slice.above hf)

theorem Cut.prefix_le (q : Cut h a b) (hu : a ≤ W) :
    U₀ ≤ 2*S₀*x₀ := by
  have hm := q.slice.shape
  have hv : ((a+W:ℕ):ℝ) ≤ 2*(W:ℝ) := by
    rw [Nat.cast_add];linarith only [Nat.cast_le (α := ℝ) |>.mpr hu]
  exact Balance.prefix_cost hm.pos hm.rate hm.rare q.slice.clock.1 (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.le_add_left ..)) hv

theorem Watch.debt_le (q : Watch h a b ρ) (hc : Prepared P.model)
    (hl : P.model.D.Lip L) (hu : a ≤ W)
    (hx : P.near b ρ d x) (hp : P.model.poisson ι w) :
    |(dev₀) - S₀*(rate₀ - avg₀)| ≤ S₀*(debt) := by
  have ht : (t₀:ℝ) ≤ S₀ := by
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (q.space.trans (q.observe.width.trans (Nat.le_add_left ..)))
  have hb : 0 ≤ stopPrice := by unfold penalty;positivity
  have hf := Balance.costs (D := Balance.multiplier P.model L) (e := error₁)
    (f := ν₀) (Short.unit_pos b.N_pos).le (unit_le b.N_pos) (Nat.cast_nonneg _) ht
    (q.toCut.prefix_le hu) P.model.K_pos.le hb (Chance.pos (μ) _)
    (q.toCut.detection (checks_subset P.n d))
  have he := q.window hc hl hx hp
  rw [Nat.cast_add (s₀)] at he
  refine he.trans (hf.trans_eq ?_)
  unfold tol
  ring

theorem Pilot.debt (h : P.Pilot η r) (hl : P.model.D.Lip L)
    (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ b in conv, P.model.K*(3*(5*(period P.n:ℝ)+2)+2+(P.penalty+2))*Short.unit b.N +
      (Balance.multiplier P.model L*(Signal.amplify h.ready.built*P.tolerance+1))*P.rawError b.N +
      (2*P.model.K)*P.discarded b.N ≤ ε * Timing.fee K b.N := by
  have hm := P.model.K_pos
  have hd := mul_nonneg (Balance.multiplier_nonneg hl)
    (add_nonneg (mul_nonneg (Signal.amplify_nonneg h.ready.built)
      (zero_le_one.trans P.tolerance_one)) zero_le_one)
  filter_upwards [(budgets.grow _).eventually
    (Balance.discount hk he (unitPrice) hd hm S.program.at_least),
    h.ready.discard K (by positivity : 0 < ε/3/(2*K₀))] with b hh hf
  exact hh _ hf

theorem Pilot.within (h : P.Pilot η r) (hc : Prepared P.model) (a : ℕ) (ρ : ℝ)
    (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ b in conv, Watch h a b ρ → ∀ (d : Bool) x, P.near b ρ d x →
      ∀ (ι : Initial P.d b) w, P.model.poisson ι w →
        let s := a+h.duration b
        let Q' := P.B.table.make P.ε P.θ
        let F' := checks P.n d
        let σ := Balance.endAt (Attempt.any Q' F' a s b.K) (Innovation.date Q' F' a s b.K)
          s (P.date b.N)
        let V := fun y => Bias.grid b w (cell b y)
        |V x - (reel h.scene.legal b.N (h.endTime a b)).E
           (fun z => V (Empirical.actual Q' b x z (σ z))) -
           s*(Balance.rate P.model d - P.model.avg ι)| ≤
           s*(ε*Timing.fee K b.N) := by
  obtain ⟨L,hl⟩ := P.model.D.lip
  filter_upwards [h.debt hl hk he,(budgets.grow _).eventually
    (h.scene.grow.eventually (eventually_ge_atTop a))] with b hh hu q d x hx ι w hp
  exact (q.debt_le hc hl hu hx hp).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

end Plant
end Calendar
end Competing
