module
public import Solutions.Play.Maximum

/-! Exact triangular summation and the common error scale in physical units. -/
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


theorem raw_signal (P : Plant S) (b : Budget)
    (z : ℕ → Row (2*P.n) (memory P.n) b.N) (i d) :
    P.signal b z i d = P.multiplier * Timing.σ b.N *
      Signal.rawSum P.screen (P.B.table.make P.ε P.θ) b z d (period P.n) (i+1) := by
  have hp := b.N_real
  have he := Signal.raw_eq (B := P.B) (ε := P.ε) (θ := P.θ) (w := P.U.coeff)
    (b := b) (a := d) z (i+1)
  change Signal.rawSum P.screen (P.B.table.make P.ε P.θ) b z d (period P.n) (i+1) = _ at he
  rw [he,signal,Timing.σ]
  field_simp

theorem Scheduled.score (hs : P.Scheduled b) (j : Fin 2) :
    (∑ i ∈ range n₀, W i (side j)) = amp * Z j := by
  have hp := hs.positive
  rw [sample,Signal.statistic_eq _ _ _ _ _ _ (length_pos _) j,Timing.amp]
  simp only [raw_signal,← mul_sum]
  field_simp

theorem Scheduled.estimate (hs : P.Scheduled b) (hf : P.within b R f z)
    (hi : i < m₀) (c : Bool) :
    |W i c - norm₀ * f c (i+1)| ≤ size₀ := by
  have hp := hs.ready.mult
  have hh := Timing.sigma_pos b.N_pos
  rw [raw_signal,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < norm₀)]
  refine (mul_le_mul_of_nonneg_left (hf c i hi) (by positivity : 0 ≤ norm₀)).trans_eq ?_
  rw [Timing.spread];ring

theorem Scheduled.max_signal (hs : P.Scheduled b) (hf : P.within b R (fun _ _ => 0) z)
    (hi : i < m₀) (c : Bool) : |W i c| ≤ size₀ := by
  simpa only [mul_zero,sub_zero] using hs.estimate hf hi c

theorem cap_small (P : Plant S) (hA : 0 < A) :
    ∀ᶠ b in budgets P.model.J.closed,
      P.rate*P.tol b.N ≤ A*Timing.spread b.N (P.count b.N) := by
  filter_upwards [(budgets.grow _).eventually
    (Timing.small_error (exp_large S) (P.rate*P.tolerance) hA)] with b hh
  rw [tol,← mul_assoc]
  exact hh

theorem Scheduled.max_both (hs : P.Scheduled b) (hR : 0 < R)
    (hf : P.within b R (fun _ _ => 0) z) (he : cap ≤ sp) :
    ∀ i, i < m₀ → ∀ c, |W i c| ≤ (stepv) (M₁ * R + 1) - cap := by
  intro i hi c
  have hh : 1 ≤ Timing.root k₀ := by
    unfold Timing.root;rw [Nat.le_sqrt,one_mul,Nat.le_sqrt,one_mul];have := hs.big;omega
  have ht := hs.ready.mult
  have hz := Timing.spread_pos b.N_pos hs.positive
  have hu := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ M₁*R+1)
    (by exact_mod_cast hh : (1:ℝ) ≤ Timing.root k₀)) hz.le
  linarith only [hs.max_signal hf hi c,he,hu]

end Plant
end Calendar
end Competing
