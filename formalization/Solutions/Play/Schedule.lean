module
public import Solutions.Play.Clock

/-! For all sufficiently large budgets in the full band, the same comparison horizon and tolerances work on every path. -/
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


structure Scheduled (P : Plant S) (b : Budget) : Prop where
  ready : P.Ready
  quota : b.alpha ∈ P.model.J.closed
  big : 10 ≤ P.ticks b.N
  quiet : Relay.Mild P.U P.w P.δ P.ε P.θ (P.rawError b.N)
  margin : Relay.Margin (P.tol b.N) (P.last b.N)
  accurate : Relay.AccurateThrough P.U (P.tol b.N) (P.last b.N)
  closed : P.tol b.N * (2*(P.U.R:ℝ))^(P.count b.N+1) ≤ 1/100
  settled : Relay.settledFrom P.δ S.cycles < P.count b.N
  slack : P.stop b.N + 2*Relay.wait P.δ + Relay.startBy P.δ + 6100 ≤ P.last b.N
  shift : (P.ticks b.N:ℝ) ≤ 2^Timing.half (P.ticks b.N)

theorem raw_pos (P : Plant S) (hN : 0 < n) (hk : 1 ≤ P.ticks n) : 0 < P.rawError n := by
  have hh : 1 ≤ Timing.root (P.ticks n) := by
    unfold Timing.root
    rw [Nat.le_sqrt,one_mul,Nat.le_sqrt,one_mul];exact hk
  have ht := Timing.sigma_pos hN
  change 0 < Timing.σ n * Timing.root (P.ticks n)
  exact mul_pos ht (Nat.cast_pos.mpr hh)

theorem Ready.mild (h : P.Ready) :
    ∀ᶠ N in atTop, Relay.Mild P.U P.w P.δ P.ε P.θ (P.rawError N) := by
  have hd : 0 < (P.δ:ℝ) := Rat.cast_pos.mpr h.tuned.delta
  have ha := P.raw_zero.div_const (P.ε:ℝ)
  have hb := P.raw_zero.const_mul (Signal.allowance P.B P.ε P.θ)
  rw [zero_div] at ha
  rw [mul_zero] at hb
  filter_upwards [eventually_gt_atTop 0,P.ticks_grow.eventually (eventually_ge_atTop 1),
    ha.eventually (ge_mem_nhds (by positivity : 0 < (P.δ:ℝ)/4)),
    hb.eventually (ge_mem_nhds (by positivity : 0 < (P.δ:ℝ)/40)),
    P.tol_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000))] with N hN hk he hf hg
  exact ⟨P.raw_pos hN hk,he,hf,hg⟩

theorem slack_large (P : Plant S) :
    ∀ᶠ N in atTop, P.stop N+2*Relay.wait P.δ+Relay.startBy P.δ+6100 ≤ P.last N := by
  filter_upwards [P.ticks_grow.eventually (eventually_ge_atTop
    (2*Relay.wait P.δ + Relay.startBy P.δ + 6101))] with N hn
  have ht := (Timing.grid (exp_large S) (show 4 ≤ P.ticks N by omega)).2.2.2.2
  unfold stop last;omega

theorem Ready.scheduled (h : P.Ready) :
    ∀ᶠ b in budgets P.model.J.closed, P.Scheduled b := by
  have hr := exp_large S
  have ha := zero_lt_one.trans_le P.tolerance_one
  have hg := budgets.grow P.model.J.closed
  filter_upwards [budgets.quota _,hg.eventually (P.ticks_grow.eventually (eventually_ge_atTop 10)),
    hg.eventually h.mild,hg.eventually (Timing.margin S.program.at_least ha),
    hg.eventually (Timing.program S.program ha),hg.eventually (Timing.before hr ha),
    hg.eventually (P.count_grow.eventually (eventually_gt_atTop (Relay.settledFrom P.δ S.cycles))),
    hg.eventually P.slack_large,hg.eventually (P.ticks_grow.eventually (Timing.power 1 1))]
    with b hb hk hm hv ht hh hs hl hh'
  refine ⟨h,hb,hk,hm,hv,ht,?_,hs,hl,?_⟩
  · rw [U,Timing.rate];exact hh
  rw [one_mul,pow_one] at hh';exact hh'

namespace Scheduled
variable (h : P.Scheduled b)
include h

theorem order : k₀ ≤ n₀ ∧ n₀ ≤ m₀ := by
  have ht := Timing.sizes (exp_large S) (by have := h.big;omega : 1 ≤ k₀)
  exact ⟨ht.1,ht.2.1.trans ht.2.2.1⟩

theorem positive : 0 < n₀ := (lt_of_lt_of_le (by decide : 0 < 10) h.big).trans_le h.order.1

theorem start : Relay.startBy P.δ ≤ m₀ := by
  have he := h.settled
  have ht := Relay.settled_after P.δ S.cycles
  have := h.order.2
  omega

theorem earlier : n₀*ℓ ≤ t₁ := Nat.mul_le_mul_right _ (Nat.le_succ_of_le h.order.2)

theorem enough : k₀*ℓ ≤ t₁ :=
  (Nat.mul_le_mul_right _ h.order.1).trans h.earlier

theorem measured (hz : P.racing b z) :
    Relay.Measured P.U P.w P.δ P.ε P.θ b.alpha (Y) (V₀) (e₀) t₁ η₀ :=
  h.quiet.measure (h.ready.path z) hz.2

theorem approach (hz : P.racing b z)
    (hs : Relay.Relaxed P.U S.rest P.δ a ρ) :
    ∃ u, Relay.Approach P.U P.w P.δ β₀ (Y) t₁ u m₀ η₀ n₀ S.rest a ρ := by
  obtain ⟨u,hu⟩ := hz.1
  have hn : η₀*(2*(P.U.R:ℝ))^n₀ ≤ 1/100 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hu.gains.rate])
      (Nat.le_succ _)) hu.pos.le) h.closed
  exact ⟨u,hu.closed hn h.order.2 (by omega),hs,hn,h.margin.earlier hu.pos.le h.order.2,
    (Relay.reader h.ready.computer).blank,S.quiet,h.accurate,h.ready.ratio h.quota⟩

end Scheduled

end Plant
end Calendar
end Competing
