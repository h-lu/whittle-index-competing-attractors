module
public import Solutions.Balance.Side

/-! Control the actual optimum minus Whittle reward by charging the exponentially small permanent-comparison loss separately. -/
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

local notation "δ₁" => ε/2/L₀
local notation "g₁" => P.model.D.gap b ι
local notation "sign₁" => Balance.sign side
local notation "estimate₁" => Balance.estimate P.model p
local notation "error₂" => (K₀+3)*ε

theorem Watch.time_pos (q : Watch h a b ρ) : 0 < S₀ := by
  have : 0 < (s₀) := q.slice.room.pos.trans_le (q.observe.width.trans (Nat.le_add_left ..))
  exact Nat.cast_pos.mpr this

theorem Watch.average (q : Watch h a b ρ) (hc : Prepared P.model)
    (he : 0 ≤ ε) (hv : 0 ≤ p) (hd : 0 ≤ δ) (hp : Choice h b ρ side p δ)
    (ht : tax ≤ δ) (hf : c₀*x₀ + L₀*δ ≤ ε)
    (hg : ∀ v, 0 ≤ v → Balance.extremal (G₁) (B₁) side v (S₀*ε))
    (hh : ∀ d x, P.near b ρ d x →
      |(B₁) x - (μ).E (fun z => (B₁) ((final₀) d x z)) -
       S₀*(Balance.rate P.model d - avg₀)| ≤ S₀*ε) :
    sign₁ * (avg₀ - estimate₁) ≤ (K₀+2)*ε := by
  exact Balance.stationary («μ» := μ) («G» := G₁) («Y» := final₀)
    hc.data.2.2.2.1 hv he q.time_pos (Short.unit_pos b.N_pos) hg hh
    (fun _ _ hx => q.chance hp ht hd hf hx)

theorem opt_discount {n : ℕ} {M : Construction n} (hc : Prepared M) (hk : 0 < K)
    (he : 0 < ε) : ∀ᶠ b in budgets M.J.closed, ∀ ι : Initial n b,
    |M.D.gap b ι - M.avg ι| ≤ ε*Timing.fee K b.N := by
  obtain ⟨c,_,hc',p,_,hp⟩ := hc.comparison
  filter_upwards [hp.eventually,budgets.poly _ hc' 1 zero_le_one one_pos 1,
    (budgets.grow _).eventually (Balance.scaled_inv hk he 1)]
    with b hv hb hu ι
  obtain ⟨ha,hh,hl⟩ := hv ι
  rw [one_mul,pow_one] at hb
  rw [one_mul,← one_div] at hu
  have h1 := ((le_div_iff₀ b.N_real).mpr hb).trans hu
  rw [Budget.decay,neg_mul,mul_comm,← neg_mul] at h1
  unfold Arm.gap Construction.avg
  rw [sub_sub_sub_cancel_right,abs_sub_comm,abs_of_pos ((exp_pos _).trans_le ha)]
  exact hh.trans (hl.trans h1)

theorem gap_side {a v q c ε : ℝ} (side : Bool)
    (h : Balance.sign side * (a-v) ≤ (c+2)*ε) (hv : |q-a| ≤ ε) :
    Balance.sign side * (q-v) ≤ (c+3)*ε := by
  cases side <;> simp only [Balance.sign,ite_true,ite_false,Bool.false_eq_true] at h ⊢ <;>
    linarith only [h,abs_le.mp hv]

def Guarantee {P : Plant S} {η r : ℝ} (h : P.Pilot η r)
    (b : Budget) (ρ ε : ℝ) :=
  ∀ (side : Bool) (p : ℝ), 0 ≤ p → Choice h b ρ side p (ε/2/period P.n) →
    ∀ ι : Initial P.d b, Balance.sign side*(P.model.D.gap b ι - Balance.estimate P.model p)
      ≤ (P.model.K+3)*ε

theorem Watch.guarantee (q : Watch h a b ρ) (hc : Prepared P.model) (he : 0 ≤ ε)
    (ht : tax ≤ δ₁) (hf : c₀*x₀ + L₀*(δ₁) ≤ ε)
    (ho : ∀ ι : Initial P.d b, |P.model.D.gap b ι - P.model.avg ι| ≤ ε)
    (hg : ∀ (ι : Initial P.d b) w, P.model.poisson ι w → ∀ side v, 0 ≤ v →
      Balance.extremal (G₁) (fun y => Bias.grid b w (cell b y)) side v (S₀*ε))
    (hh : ∀ d x, P.near b ρ d x → ∀ (ι : Initial P.d b) w, P.model.poisson ι w →
      |Bias.grid b w (cell b x) - (μ).E (fun z => Bias.grid b w (cell b ((final₀) d x z))) -
        S₀*(Balance.rate P.model d - P.model.avg ι)| ≤ S₀*ε) :
    Guarantee h b ρ ε := by
  intro s p hv hp ι
  obtain ⟨w,hw,_⟩ := Construction.poisson_exists hc.data.1 hc.prices ι
  exact gap_side s (q.average (ι := ι) (w := w) hc he hv (by positivity) hp ht hf
    (hg ι w hw s) (fun d x hx => hh d x hx ι w hw)) (ho ι)

theorem Ready.tax (hp : P.Ready) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ b in conv, P.toll/b.N + P.discarded b.N ≤ ε*Timing.fee K b.N := by
  filter_upwards [(budgets.grow _).eventually (Balance.scaled_inv hk
      (_root_.half_pos he) P.toll),hp.discard K (_root_.half_pos he)]
    with b hu hv
  rw [← div_eq_mul_inv] at hu
  linarith only [hu,hv]

theorem Pilot.guarantee (h : P.Pilot η r) (hc : Prepared P.model) (hr : 0 < ρ)
    (hw : ∀ᶠ b in conv, Watch h a b ρ) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ b in conv, ∀ v : ℝ, ε * Timing.fee K b.N ≤ v → Guarantee h b ρ v := by
  have hl : 0 < L₀ := Nat.cast_pos.mpr (length_pos _)
  have hd : 0 < δ₁ := by positivity
  filter_upwards [hw,h.within hc a ρ hk he,h.extreme hc hr a hk he,opt_discount hc hk he,
    h.ready.tax hk hd,(budgets.grow _).eventually
      (Balance.scaled_inv hk (_root_.half_pos he) c₀)] with b q hs hx ho ht hf v hv
  have hn := Timing.fee_pos K b.N
  have ht' : ε/2/L₀ * Timing.fee K b.N ≤ v/2/L₀ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    gcongr
  refine q.guarantee hc ((mul_pos he hn).le.trans hv) (ht.trans ht') ?_
    (fun ι => (ho ι).trans hv)
    (fun ι w hw side v hv' => (hx ι w hw side v hv').relax
      (mul_le_mul_of_nonneg_left hv q.time_pos.le))
    (fun d x hx ι w hw => (hs q d x hx ι w hw).trans
      (mul_le_mul_of_nonneg_left hv q.time_pos.le))
  rw [Short.unit,mul_div_cancel₀ _ hl.ne']
  linarith only [hv,hf]

end Plant
end Calendar
end Competing
