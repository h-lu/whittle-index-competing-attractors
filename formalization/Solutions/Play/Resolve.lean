module
public import Solutions.Play.Destination

/-! A sufficient condition for a prescribed destination at the common observation date, for the actual measured pre-decision path. -/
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


def strength (P : Plant S) (α : ℝ) :=
  1 + |Signal.allowance P.B P.ε P.θ / (P.w:ℝ)| * α

def cost (P : Plant S) (α : ℝ) := 8*P.strength α*(P.ε:ℝ)*P.w
def gain (P : Plant S) (α : ℝ) (N : ℕ) := 6*(P.strength α*Timing.σ N)

def limit (P : Plant S) (n : ℕ) := Trials.base (Relay.startBy P.δ) n
def success (P : Plant S) (b : Budget) (α : ℝ) (n : ℕ)
    (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  Trials.success (m := 2*P.n) (p := memory P.n) b
    (Innovation.error (P.B.table.make P.ε P.θ) b z) (Relay.startBy P.δ)
    (period P.n) (P.cost α) α n (P.ticks b.N)

def wins (P : Plant S) (b : Budget) (A B : ℝ) (d : Bool)
    (z : ℕ → Row (2*P.n) (memory P.n) b.N) :=
  let k := P.count b.N
  let ξ := P.rate * P.tol b.N
  let series := P.signal b z
  let output := P.finalRow b z
  (∀ i, i < P.last b.N → ∀ c, |series i c| ≤ B*Timing.root (P.ticks b.N)*Timing.spread b.N k - ξ) ∧
  ∀ m, k+1 ≤ m →
    Relay.Comparison S.cycles P.delay m (P.load b.alpha) series output ξ →
      2*(A*Timing.amp b.N k) ≤ |output k d|-|output k (!d)|

structure Test (P : Plant S) (b : Budget) (ρ A B α : ℝ) (n : ℕ) : Prop extends P.Scheduled b where
  precise : Signal.amplify ready.built * P.tol b.N ≤ ρ
  width : 1 ≤ α
  small : P.gain α b.N ≤ 1
  room : P.limit n + Timing.half (P.ticks b.N) ≤ P.ticks b.N
  fit : Timing.Fits P.U S.program.exponent b.N P.δ P.tolerance A B (P.limit n)


local notation "h₀" => P.limit n
local notation "fuel" => P.strength α
local notation "threshold" => P.cost α
local notation "ok" => P.success b α n
local notation "radius" => P.gain α b.N
local notation "stepv" => fun (B : ℝ) => B*Timing.root k₀*sp
local notation "adv" => |F₁ n₀ d| - |F₁ n₀ (!d)|


theorem strength_one (P : Plant S) (ha : 1 ≤ α) : 1 ≤ P.strength α := by
  unfold strength
  have hα : 0 < α := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem Ready.cost_pos (h : P.Ready) (ha : 1 ≤ α) : 0 < threshold :=
  mul_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (P.strength_one ha)))
    h.built.legal.eps_real) h.built.valid.lam

theorem Test.win (h : P.Test b ρ A B α n) (hz : P.racing b z)
    (hb : ok z) (hw : P.wins b A B d z) :
    P.landed b ρ d z := by
  obtain ⟨a,ha⟩ := hz.1
  have hs := h.room
  have hσ := Timing.sigma_pos b.N_pos
  have hg : sd ≤ radius := by
    unfold gain
    linarith only [hσ,mul_le_mul_of_nonneg_right (P.strength_one h.width) hσ.le]
  have hf := h.fit.2.2 _ hg
  obtain ⟨m,ht,hd⟩ := hf.resolve (h.measured ⟨⟨a,ha⟩,hz.2⟩) ha
    (Relay.reader h.ready.computer) h.accurate h.margin (fun i hi => (hz.2 i hi).trans h.quiet.bound)
    h.settled (Nat.le_add_right _ _) h.fit.1 h.fit.2.1
    (fun m hj f => (h.ready.path z).pulse f hb h.width hs h.shift hz.2 le_rfl
      (hf.last.trans hj) h.small) hw.1 hw.2
  exact h.arrives hz h.precise ht hd

theorem sd_zero : Tendsto Timing.σ atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem Ready.precise (h : P.Ready) (hρ : 0 < ρ) :
    ∀ᶠ N in atTop, Signal.amplify h.built * P.tol N ≤ ρ := by
  have ht := P.tol_zero.const_mul (Signal.amplify h.built)
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hρ)

theorem Ready.test (h : P.Ready) (hρ : 0 < ρ) (hA : 0 < A) (hB : 0 < B)
    (ha : 1 ≤ α) (n : ℕ) :
    ∀ᶠ b in budgets P.model.J.closed, P.Test b ρ A B α n := by
  have ht := Timing.fits S.program.at_least (Timing.rate S.program) (Timing.lock S.program)
    (zero_lt_one.trans_le P.tolerance_one) hA hB P.δ (P.limit n)
  have he := (sd_zero.const_mul (P.strength α)).const_mul (6:ℝ)
  simp only [mul_zero] at he
  have hh : ∀ᶠ k in atTop, P.limit n + Timing.half k ≤ k := by
    filter_upwards [Timing.half_large.eventually (eventually_ge_atTop (P.limit n)),
      Timing.window_size 2] with k hk hu
    omega
  have hg := budgets.grow P.model.J.closed
  filter_upwards [h.scheduled,hg.eventually (h.precise hρ),hg.eventually ht,
    hg.eventually (he.eventually (ge_mem_nhds zero_lt_one)),
    hg.eventually (P.ticks_grow.eventually hh)] with b hs hf hw hl hm
  exact ⟨hs,hf,ha,hl,hm,hw⟩

end Plant
end Calendar
end Competing
