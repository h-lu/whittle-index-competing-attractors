module
public import Solutions.Play.Predict
public import Solutions.Profile.Shape

/-! Post-stopping observations and the negligible share of paths that fail the race or the full-horizon error bound. The conditional law here is the true law. -/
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
variable {G : Set ℝ}
local notation "reg" => P.regular b F
local notation "diff" => P.delta b
local notation "scale₁" => (n₀:ℝ)*√n₀
local notation "error₁" => (ℓ:ℝ)*(F*D)^2/Λ^2


structure Post (P : Plant S) (b : Budget) where
  Ω : Type
  μ : Chance Ω
  X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N

namespace Post

def trial (H : Post P b) := P.trial H.μ b H.X (P.count b.N)
def racing (H : Post P b) := P.racing b ∘ H.X
def reaches (H : Post P b) (ρ : ℝ) (d : Bool) := P.landed b ρ d ∘ H.X
def score (H : Post P b) := P.sample b ∘ H.X

structure Valid {P : Plant S} {η r : ℝ} {b : Budget} (H : Post P b)
    (h : P.Experiment η r) (C : ℝ) : Prop where
  follows : Law h.scene.legal b H.μ (P.duration b.N) H.X
  rare : H.μ.pr (fun w => ¬H.racing w) ≤ C/b.N + P.discarded b.N

end Post


variable {H : Post P b} {J : ℕ → Budget} {seq : ∀ i, Post P (J i)}
local notation "good" => fun i => Post.racing (seq i)
local notation "found" => fun i => Post.reaches (seq i)
local notation "val₀" => fun i => P.reading (J i)
local notation "arr" => fun i => Post.trial (seq i)
local notation "μ₀" => fun i => Post.μ (seq i)
local notation "score₀" => fun i => Post.score (seq i)

theorem Ready.negligible (h : P.Ready) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ b in conv, D/b.N+P.discarded b.N ≤ ε := by
  filter_upwards [h.discard 0 (by positivity : 0 < ε/2),
    ((budgets.N P.model.J.closed).const_div_atTop D).eventually
      (ge_mem_nhds (by positivity : 0 < ε/2))] with b hd hh
  simp only [Timing.fee,neg_zero,zero_mul,exp_zero,mul_one] at hd
  change D/b.N ≤ ε/2 at hh
  linarith only [hh,hd]

theorem follow_mk {m p : ℕ} {Ω : Type} (μ : Chance Ω) (b : Budget)
    (X : Ω → ℕ → Row m p b.N) (n : ℕ) (f : ℕ → V (size m p)) (L a : ℕ) (e : ℝ)
    (z : Ω) (hf : ∀ i, a ≤ i → i < n*L → ‖Empirical.point b (X z i)-f i‖ ≤ e) :
    (Trial.mk b Ω μ X n f).follows L a e z := hf

theorem Ready.burn (h : P.Ready) (he : 0 < ε) :
    ∃ a : ℕ, ∀ᶠ b in conv, ∀ H : Post P b, ∀ z : H.Ω, H.racing z →
      H.trial.follows (ℓ) a ε z := by
  have hm := Signal.amplify_nonneg h.built
  let q := ε / (8*(Signal.amplify h.built+1))
  have hq : 0 < q := by unfold q;positivity
  have h₁ : Signal.amplify h.built * (8*q) ≤ ε := by
    have hh : q*(8*(Signal.amplify h.built+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hq]
  obtain ⟨a,ha⟩ := Relay.relaxed (Relay.quiet_program S) P.δ hq
  refine ⟨(a+3)*ℓ+3*span P.n,?_⟩
  filter_upwards [h.scheduled, (budgets.grow _).eventually
    (P.raw_zero.eventually (ge_mem_nhds (by positivity : 0 < 8*q)))] with b hb ht
  intro H z hz
  apply follow_mk H.μ b H.X (P.count b.N) (P.nominal b.alpha)
  intro i hi hu
  exact (hb.follows (z := H.X z) hz ha ht hi hu).trans h₁

theorem reference (hj : Tendsto J atTop conv)
    (hs : ∀ᶠ i in atTop, (seq i).Valid h D) :
    Reference h (arr) := by
  have hk := (budgets.grow _).comp hj
  refine ⟨P.count_grow.comp hk, hj.eventually (budgets.quota _),?_,?_,?_⟩
  · filter_upwards [hj.eventually h.ready.scheduled,hs] with i hi hh
    exact Signal.shorten hh.follows hi.earlier
  · exact .of_forall (fun i => by simp only [Post.trial,trial])
  intro δ hd
  obtain ⟨a,ha⟩ := h.ready.burn hd
  refine ⟨a,?_⟩
  filter_upwards [hj.eventually ha,hs,hj.eventually (h.ready.negligible D hd)] with i hi hh hu
  exact ((seq i).μ.incl (fun z => mt (hi (seq i) z))).trans (hh.rare.trans hu)

end Plant
end Calendar
end Competing
