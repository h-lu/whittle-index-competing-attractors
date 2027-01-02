module
public import Solutions.Play.Score
public import Solutions.Spectrum.Cells

/-! The physical schedule has small deterministic trailing discrepancy on compact regular quota sets. The same innovations from all dates are counted in the stochastic discrepancy estimate. -/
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

variable {f : Bool → ℕ → ℝ} {g : ℕ → ℝ}
local notation "rs" => Signal.rawSum P.screen Q b z
local notation "sh" => Signal.impulse P.U d g
local notation "shift" => fun a => Signal.drift g d a
local notation "bound₁" => P.durationFactor * D^2 / R^2

local notation "cmp" => fun m => Relay.Comparison S.cycles P.delay m I₀ (W) (F₁) (cap)
local notation "norm₀" => M₁ * sd
local notation "size₀" => M₁ * R * sp
local notation "code₀" => programAt ξ₀
local notation "param" => (Tape.h code₀ (stage b.N):ℝ)
local notation "sched" => Machine.Timed.Regular S.cycles P.delay code₀ (stage b.N) n₀ I₀


open Machine

def regular (P : Plant S) (b : Budget) (F : ℝ) :=
  Timed.Regular S.cycles P.delay (programAt (P.model.ξ b.alpha))
    (stage b.N) (P.count b.N) (P.load b.alpha) F

def delta (P : Plant S) (b : Budget) (a : Bool) (i : ℕ) :=
  Timed.mark (Timed.chosenBit S.cycles P.delay (P.load b.alpha) i = a) -
    Timed.fraction a (programAt (P.model.ξ b.alpha)) (stage b.N)

def tracks (P : Plant S) (b : Budget) (Λ : ℝ) (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  let n := P.count b.N
  ∀ a, |∑ i ∈ range n, P.delta b a i *
    Signal.rawSum P.screen (P.B.table.make P.ε P.θ) b z a (period P.n) (i+1)| ≤ Λ * (n*√n)


variable {G : Set ℝ}
local notation "reg" => P.regular b F
local notation "diff" => P.delta b
local notation "scale₁" => (n₀:ℝ)*√n₀
local notation "error₁" => (ℓ:ℝ)*(F*D)^2/Λ^2


theorem Scheduled.grid (hs : P.Scheduled b) :
    Timed.ScaleWindow (4*Timing.unit r₀) (stage b.N) n₀ :=
  Timing.program_window (exp_large S) (by have := b.pos;have := b.lt;omega)
    ((by decide : 1 ≤ 10).trans hs.big) hs.order.1 hs.order.2

theorem Ready.regular (h : P.Ready) (hg : IsCompact G) (hu : G ⊆ P.model.regularQuotas)
    (hF : 0 < F) :
    ∀ᶠ b in budgets G, P.regular b F := by
  have ht := hg.image P.model.continuous_scale
  have hh : ∀ x ∈ P.model.ξ '' G, x ∉ boundaries := by
    rintro x ⟨q,hq,rfl⟩;exact (hu hq).2
  have he := Timed.regular (4*Timing.unit r₀) P.delay P.h
    (lt_of_lt_of_le (by decide : 0 < 8) S.cycles_size) ht hh hF
  have hi : budgets G ≤ budgets P.model.J.closed := budgets.mono fun _ hx => (hu hx).1
  filter_upwards [h.scheduled.filter_mono hi,budgets.quota G,
    (budgets.grow _).eventually (stage_limit.eventually he)] with b hs hb hj
  exact hj _ hs.grid _ (Set.mem_image_of_mem _ hb) _ (h.loaded hs.quota)

theorem Scheduled.tracking (hs : P.Scheduled b) (hx : day) (hd : P.bounded D)
    (hr : reg) (hΛ : 0 < Λ) :
    μ.pr (fun w => ¬ P.tracks b Λ (X w)) ≤ 2*error₁ := by
  let bad := fun a w => Λ*(scale₁) ≤ |∑ i ∈ range n₀, diff a i *
    Signal.rawSum P.screen (Q) b (X w) a (ℓ) (i+1)|
  have he (a : Bool) : μ.pr (bad a) ≤ error₁ :=
    Signal.rare (G := P.screen) (a := a) (g := diff a) hx hs.earlier (length_pos _) hs.positive
      (hd.2 a) (fun i hi => Relay.Comparison.trailing (d := a) hr hi) hΛ
  refine le_trans (μ.cover (q := bad false) (r := bad true) ?_) (by linarith only [he false,he true])
  intro w hw
  unfold tracks at hw
  dsimp only at hw
  push Not at hw
  obtain ⟨a,ha⟩ := hw
  have hh : bad a w := ha.le
  cases a <;> simp [hh]

theorem Ready.tracks_scale (hs : P.Ready) (hh : P.tracks b Λ z) (a : Bool) :
    |∑ i ∈ range n₀, diff a i * W i a| ≤ M₁*Λ*amp := by
  have hp := hs.mult
  have hσ := Timing.sigma_pos b.N_pos
  simp only [raw_signal,mul_left_comm (diff a _) (norm₀),← mul_sum]
  rw [abs_mul,abs_of_pos (by positivity : 0 < norm₀)]
  exact (mul_le_mul_of_nonneg_left (hh a) (by positivity : 0 ≤ norm₀)).trans_eq
    (by rw [Timing.amp];ring)

theorem Scheduled.correction (hs : P.Scheduled b) (hR : 0 < R) (hr : reg)
    (hf : |param-u| ≤ F) (he : cap ≤ A*sp)
    (hb : 3*F*(M₁*R) ≤ A) (hc : M₁*Λ ≤ A)
    (hz : P.within b R (fun _ _ => 0) z) (ht : P.tracks b Λ z)
    (hi : n₀+1 ≤ t) (hw : (cmp) t) (j : Fin 2) :
    |F₁ n₀ (side j) - Relay.Comparison.weightOf u (side j) * (amp * Z j)| ≤ 3*A*amp := by
  have hp := hs.ready.mult
  have hσ := Timing.spread_pos b.N_pos hs.positive
  have h₁ : 0 < amp := Timing.amp_pos b.N_pos hs.positive
  have hg := hw.weighted (d := side j) hr hi hf
    (fun i hi => hs.max_signal hz (hi.trans_le hs.order.2) (side j))
    (by positivity) (hs.ready.tracks_scale ht (side j))
  rw [← hs.score j]
  refine hg.trans ?_
  have h₂ := mul_le_mul_of_nonneg_right hb h₁.le
  have h₃ := mul_le_mul_of_nonneg_right hc h₁.le
  rw [Timing.amp_eq] at h₂ h₃ ⊢
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n₀)]

theorem Scheduled.ordinary (hs : P.Scheduled b) (hR : 0 < R) (hr : reg)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hf : |param-u| ≤ F) (he : cap ≤ A*sp) (hg : cap ≤ sp)
    (hb : 3*F*(M₁*R) ≤ A) (hc : M₁*Λ ≤ A)
    (hz : P.within b R (fun _ _ => 0) z) (ht : P.tracks b Λ z)
    (hd : 8*A < Logic.sgn d * Gauss.lead u (Z)) :
    P.wins b A (M₁*R+1) d z := by
  refine ⟨hs.max_both hR hz hg,fun t hi hw => ?_⟩
  have hh := hs.correction hR hr hf he hb hc hz ht hi hw
  have ha := (Timing.amp_pos b.N_pos hs.positive).le
  have h₁ := Relay.Comparison.advantage («Y» := F₁) («Z» := Z) (n := n₀) d ha hu (hh 1) (hh 0)
  linarith only [h₁,mul_le_mul_of_nonneg_left hd.le ha]

end Plant
end Calendar
end Competing
