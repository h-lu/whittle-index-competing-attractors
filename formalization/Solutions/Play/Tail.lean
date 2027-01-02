module
public import Solutions.Play.Early
public import Solutions.Timing.Log

/-! The entire comparison uses a linear number of periods in the grid index. The discarded uniform error is negligible even against the price of the tilt. -/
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


def durationFactor (P : Plant S) := (((2*Timing.unit S.program.exponent : ℕ):ℝ)+1) * period P.n

theorem df_pos (P : Plant S) : 0 < P.durationFactor := by
  unfold durationFactor;have := length_pos P.n;positivity

theorem Scheduled.duration (hs : P.Scheduled b) : (t₁:ℝ) ≤ P.durationFactor*k₀ := by
  have ht := (Timing.horizon_size (exp_large S) (N := b.N)
    (by exact le_trans (by decide : 1 ≤ 10) hs.big)).2
  rw [Plant.duration,durationFactor,mul_right_comm _ (period P.n:ℝ)]
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using! ht)
    (by positivity)

theorem tail_test {p X C D : ℝ} (hd : 0 ≤ D) (he : 0 < ε)
    (h : (exp C+D)/exp (p/2*X) ≤ min 1 ε) :
    D / exp (p*X) ≤ ε * exp (-C) := by
  rw [le_min_iff,div_le_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)] at h
  have h₁ : exp C ≤ exp (p/2*X) := by linarith only [h.1,hd]
  have h₂ : D ≤ ε * exp (p/2*X) := by linarith only [h.2,exp_pos C]
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  have hh := mul_le_mul h₂ h₁ (exp_pos _).le (by positivity)
  rwa [mul_assoc,← exp_add,show p/2*X + p/2*X = p*X by ring] at hh

def discarded (P : Plant S) (N : ℕ) :=
  (P.duration N:ℝ) * Innovation.tail P.d N (P.rawError N)

theorem Ready.discard (h : P.Ready) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ b in conv, P.discarded b.N ≤ ε*Timing.fee C b.N := by
  let p := Concentration.rate P.d
  let D := Concentration.bound P.d
  have hp : 0 < p := Concentration.rate_pos (size_pos ..)
  have hd : 0 < D := Concentration.bound_pos (size_pos ..)
  have ht := Timing.uniform (exp_large S) (by positivity : 0 < p/2)
    (by positivity : 0 < min 1 ε) C (P.durationFactor*D)
  filter_upwards [h.scheduled,(budgets.grow _).eventually ht] with b hb hh
  have hs := tail_test (by have := P.df_pos;positivity :
    0 ≤ P.durationFactor*D*(P.ticks b.N)) he hh
  change ((P.duration b.N):ℝ) * (D / exp (p*b.N*(Timing.error b.N (P.ticks b.N))^2)) ≤ _
  rw [Timing.exponent b.N_pos,← mul_div_assoc,Timing.fee,neg_mul]
  refine le_trans (div_le_div_of_nonneg_right ?_ (exp_pos _).le) hs
  rw [mul_right_comm P.durationFactor]
  exact mul_le_mul_of_nonneg_right hb.duration hd.le

theorem Scheduled.small (hs : P.Scheduled b) (hx : day) :
    μ.pr (fun w => ¬Small (Q) b t₁ δ₀ (X w)) ≤ P.discarded b.N :=
  hx.small hs.quiet.pos.le

end Plant
end Calendar
end Competing
