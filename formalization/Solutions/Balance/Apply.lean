module
public import Solutions.Balance.Watch

/-! Apply the cost estimate to the actual plant. The pricing vector changes rewards only. The comparison starts at phase zero, which need not be the trigger phase. -/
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


theorem packed (P : Plant S) : P.model = P.A.pack P.v P.T := P.identity

theorem packed_stationary {m p : ℕ} (A : Hardware m p)
    {v : QVec (size m p)} {U : Tuning m p} {M : Construction (size m p)}
    (he : M = A.pack v U) : M.π = A.π := by subst M;rfl

theorem stationary_vector (P : Plant S) : P.model.π = P.A.π :=
  packed_stationary P.A P.packed

theorem Ready.center (hp : P.Ready) (hq : b.alpha ∈ P.model.J.closed) (d : Bool) :
    Balance.center P.model b.alpha (P.base b.alpha d) d := by
  cases d
  · change P.base b.alpha false = P.model.π
    rw [base_false,stationary_vector]
  change P.base b.alpha true ∈ P.model.H b.alpha
  rw [base_true,P.identity,hp.control.sites hq]
  exact mem_image.mpr ⟨0,mem_range.mpr (length_pos _),rfl⟩

theorem process : P.model.D = ((Q).device.arm P.v).real := rfl

theorem same_fluid {m p : ℕ} (A : Hardware m p) (v : QVec (size m p)) (q : ℝ) :
    (A.arm v).real.fluid q = (A.arm 0).real.fluid q := rfl

theorem error_step {m p : ℕ} {A : Plan m p} {y : ℕ → Row m p b.N}
    (he : Small A b t ε (Chance.shift u y)) (hj : j < t) :
    ‖Empirical.point b (y (u+(j+1))) - (A.device.arm 0).real.fluid b.alpha
      (Empirical.point b (y (u+j)))‖ ≤ ε := by
  have hh := he (j+1) hj
  rw [Innovation.error,Innovation.diff,Innovation.centre] at hh
  exact hh

theorem empirical_block {m p : ℕ} {A : Plan m p} {M : Construction (size m p)}
    {Ω : Type} {ν : Chance Ω} {y : Ω → ℕ → Row m p b.N}
    {v : QVec (size m p)} (he : M.D = (A.device.arm v).real)
    {c : V (size m p)} (hc : Prepared M) (hq : b.alpha ∈ M.J.closed)
    (hx : Balance.center M b.alpha c d) (hl : M.D.Lip L)
    {e e' B : ℝ} (hp : 0 ≤ e) (hp' : 0 ≤ e')
    (hf : ν.pr (fun z => ¬‖Empirical.point b (y z u) - c‖ ≤ e ∨
      ¬ Small A b M.L e' (Chance.shift u (y z))) ≤ B) :
    |∑ j ∈ range M.L, Balance.run M d ν (fun z i => cell b (y z i)) (u+j)| ≤
      M.L * (Balance.multiplier M L * (e+e') + M.K * B) := by
  refine Balance.block hc hq hx hl (add_nonneg hp hp') hf ?_ ?_
  · intro z hz
    exact le_trans (not_not.mp (not_or.mp hz).1) (le_add_of_nonneg_right hp')
  intro z hz j hj
  rw [he,same_fluid]
  exact le_trans (error_step (y := y z) (not_not.mp (not_or.mp hz).2) hj)
    (le_add_of_nonneg_left hp)

theorem Watch.block (q : Watch h a b ρ) (hc : Prepared P.model) (hl : P.model.D.Lip L)
    (hx : P.near b ρ d x) (hu : a+W ≤ u) (ht : u+P.model.L ≤ s₀)
    (hm : u ≡ 0 [MOD P.model.L]) :
    |∑ j ∈ range P.model.L, (loss₀) (u+j)| ≤ P.model.L * (A₀) := by
  exact empirical_block (A := Q) (v := P.v) (y := Empirical.actual Q b x) (u := u)
    (e := work₀) (e' := δ₀) (ν := μ) process hc q.scheduled.quota
    (h.ready.center q.scheduled.quota d) hl q.size q.scheduled.quiet.pos.le (q.suspect hx hu ht hm)

theorem Watch.cost_nonneg (q : Watch h a b ρ) (hl : P.model.D.Lip L)
    : 0 ≤ A₀ := by
  have hp := Chance.pos (μ) (hit₂)
  have hs : 0 ≤ stopPrice := by unfold penalty;positivity
  have hn := discarded_nonneg P b.N
  exact add_nonneg (mul_nonneg (Balance.multiplier_nonneg hl) q.regular)
    (mul_nonneg P.model.K_pos.le (by positivity))

theorem Watch.duration_mod (_q : Watch h a b ρ) :
    H ≡ 0 [MOD ℓ] := by
  rw [Nat.modEq_zero_iff_dvd,Pilot.duration,Short.horizon]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right ..)
    (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp (Calendar.multiple P.n)) _)) _

theorem Watch.window (q : Watch h a b ρ) (hc : Prepared P.model) (hl : P.model.D.Lip L)
    (hx : P.near b ρ d x) (hp : P.model.poisson ι w) :
    |(dev₀) - ((s₀:ℕ):ℝ)*(rate₀ - avg₀)| ≤
      (((s₀)+t₀:ℕ):ℝ)*(K₀ * p₀) + (((a+W:ℕ):ℝ)*K₀ + ((s₀:ℕ):ℝ)*(A₀)) := by
  have hw : W ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have ha : a+W ≡ 0 [MOD ℓ] := q.observe.multiple.add hw
  have hs : s₀ ≡ 0 [MOD ℓ] := q.observe.multiple.add q.duration_mod
  have hd : a+W ≤ s₀ := Nat.add_le_add_left q.observe.width _
  have hm : ℓ ∣ (s₀) - (a+W) := (Nat.modEq_iff_dvd' hd).mp (ha.trans hs.symm)
  have ht : (s₀) + t₀ ≤ T₀ := le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) q.time
  exact Balance.total (P := Q) (v := P.v) (h := h.scene.legal) (b := b)
    (x := x) (s := s₀) (u := t₀) (a := a+W) (d := d)
    process hc.data.1 hp (date_stop (checks_subset P.n d)) ht (q.cost_nonneg (d := d) hl)
    hd hm ha (fun _ => q.block hc hl hx)

end Plant
end Calendar
end Competing
