module
public import Solutions.Decrease.Base
public import Solutions.Balance.Transfer

/-! Using inexpensive access to the two moving neighborhoods and the stopped drift bound, control the maximum mean hitting time by the detection horizon divided by the trial probability scale. -/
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

variable {θ : ℝ} {hc : Prepared P.model}
local notation "M₀" => P.model.T₀ b

local notation "f₁" => fun z => Empirical.actual Q b x z
  (Balance.endAt (other₁) (Innovation.date Q (singleton J₁) a (s₀) b.K) (s₀) t₀ z)
local notation "h₁" => Innovation.date Q (singleton J₁) a (s₀) b.K
local notation "new₁" => Innovation.after Q b x (h₁)
local notation "tax" => P.toll/b.N + ν₀
local notation "rad" => (P.model.radius:ℝ)
local notation "first₁" => (P.model.cycleCost-1)/4
local notation "time₁" => h.toExperiment.time b

variable {hd : P.model.D.Stochastic}
local notation "two₀" => Arm.wChain hd b
local notation "wait₀" => P.model.wait hd
local notation "up₀" => (1-x₀/4)*M₀ + (((s₀)+t₀:ℕ):ℝ)


theorem Watch.wait (q : Watch h a b ρ) (hr : 0 < rad)
    (hθ : θ ≤ rad/(P.d+1:ℝ)) (he : work₀ ≤ θ) (ht : tax ≤ 1/2)
    (hθ' : θ ≤ ρ) (hp : (two₀).absorbing P.model.base)
    (hm : ∀ i : Cell P.d b, (wait₀) i ≤ M₀)
    (d : Bool) (i : Cell P.d b) (hi : ‖Cell.pt i - P.base b.alpha d‖ ≤ θ) :
    (wait₀) i ≤ up₀ := by
  obtain ⟨x,rfl⟩ := Balance.full (2*P.n) (memory P.n) b i
  have hn := (hp.nonneg _).trans (hm (cell b x))
  cases d
  · unfold Construction.wait
    rw [hp.zero (shrink_base hr hθ hi)]
    have hh := unit_le b.N_pos
    exact add_nonneg (mul_nonneg (by linarith) hn) (Nat.cast_nonneg _)
  have hy : P.near b ρ true x := hi.trans hθ'
  exact Decrease.waiting (h := h.scene.legal) (v := P.v) (P := Q) (b := b) (x := x)
    (u := t₀) (s := s₀) (T := T₀) process hd hp
    (date_stop (n := P.n) (F := singleton J₁) (a := a) (K := b.K)
      (checks_subset P.n true))
    q.before_time hn hm (q.down hr hy hθ he ht)

theorem Pilot.wait_upper (h : P.Pilot η r) (hc : Prepared P.model)
    (hw : ∀ᶠ b in conv, Watch h a b ρ) (hr : 0 < ρ) :
    ∀ᶠ b in conv, Short.unit b.N * P.model.T₀ b ≤ 12*((a+h.duration b:ℕ):ℝ) := by
  have hR := hc.regions.radius
  let θ := min ρ ((P.model.radius:ℝ)/(P.d+1:ℝ))
  have hθ : 0 < θ := lt_min hr (by positivity)
  have ht := h.transfer hc
  filter_upwards [hw,h.travel hc hθ,hc.regions.duration ht,
    (budgets.grow _).eventually (h.ready.precise hθ),
    h.ready.negligible P.toll (by norm_num : (0:ℝ) < 1/2)]
      with b q hv hm he hu
  have hs : b.decay (-(Scale.rare P.δ P.ε/4)) ≤ ((a+h.duration b:ℕ):ℝ) :=
    (le_mul_of_one_le_left (b.decay_pos _).le P.model.K_one).trans (hv.2.trans
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) (unit_le b.N_pos)).trans
        (Nat.cast_le.mpr (Nat.le_add_left ..))))
  exact Decrease.maximum hm.1 hv.1 hs q.short hm.2.2.2
    (q.wait hR (min_le_right ..) he hu (min_le_left ..) hm.1 hm.2.2.1)

end Plant
end Calendar
end Competing
