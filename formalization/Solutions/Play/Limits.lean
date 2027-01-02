module
public import Solutions.Play.Post

/-! Lower estimates for both empirical destinations along an arbitrary convergent sequence of programmed weights. No separation of the destination neighborhoods is needed. -/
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

variable {H : Post P b} {J : ℕ → Budget} {seq : ∀ i, Post P (J i)}
local notation "good" => fun i => Post.racing (seq i)
local notation "found" => fun i => Post.reaches (seq i)
local notation "val₀" => fun i => P.reading (J i)
local notation "arr" => fun i => Post.trial (seq i)
local notation "μ₀" => fun i => Post.μ (seq i)
local notation "score₀" => fun i => Post.score (seq i)

local notation "goal₁" => fun i => Post.reaches (seq i) ρ true
local notation "goal₀" => fun i => Post.reaches (seq i) ρ false
local notation "prob" => P.model.selectProb

open MeasureTheory ProbabilityTheory

theorem Post.Valid.ensure (hv : H.Valid h D) (δ ε : ℝ)
    (hn : D/b.N + P.discarded b.N ≤ ε/2)
    (hp : Predicts h b u ρ δ (ε/2)) (d : Bool) :
    H.μ.pr (fun w => δ < Logic.sgn d * Gauss.lead u (H.score w) ∧ ¬ H.reaches ρ d w) ≤ ε := by
  have hh := hp hv.follows d
  refine le_trans (H.μ.cover ?_) ((add_le_add (hv.rare.trans hn) hh).trans (add_halves ε).le)
  rintro w ⟨hw,hh'⟩
  exact or_iff_not_imp_left.mpr fun hm => ⟨hw,not_not.mp hm,hh'⟩

theorem ensures (hG : IsCompact G) (hp : G ⊆ P.model.regularQuotas)
    (hj : Tendsto J atTop (budgets G))
    (hs : ∀ᶠ i in atTop, (seq i).Valid h D)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ht : Tendsto (val₀) atTop (𝓝 u)) (hρ : 0 < ρ) (d : Bool) :
    Gauss.Ensures (μ₀) (score₀) (fun x => Logic.sgn d * Gauss.lead u x)
      (fun i => Post.reaches (seq i) ρ d) := by
  intro δ hd ε he
  have hi : Tendsto J atTop conv := hj.mono_right (budgets.mono fun _ hx => (hp hx).1)
  obtain ⟨F,hF,hf⟩ := h.predict hG hp hρ hd (show 0 < ε/2 by positivity)
  filter_upwards [hs,hj.eventually hf,hi.eventually (h.ready.negligible D (show 0 < ε/2 by positivity)),
    ht.eventually (Metric.ball_mem_nhds u hF)] with i hv hw hh hu'
  have hx : |P.reading (J i)-u| ≤ F := by
    rw [← Real.dist_eq];exact (show dist (P.reading (J i)) u < F from hu').le
  exact hv.ensure δ ε hh (hw u hu hx) d

theorem reading_unit (P : Plant S) (b : Budget) : P.reading b ∈ Set.Icc (0:ℝ) 1 :=
  Timed.fraction_unit true _ _

theorem Ready.cont (h : P.Ready) : ContinuousOn prob (Set.Icc (0:ℝ) 1) :=
  (Gauss.chance_cont h.positive).congr (fun _ => Gauss.formula h.positive)

theorem lower (hG : IsCompact G) (hp : G ⊆ P.model.regularQuotas)
    (hj : Tendsto J atTop (budgets G))
    (hs : ∀ᶠ i in atTop, (seq i).Valid h D)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ht : Tendsto (val₀) atTop (𝓝 u))
    (hρ : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      prob (P.reading (J i))-ε ≤ (seq i).μ.pr ((seq i).reaches ρ true) ∧
      1-prob (P.reading (J i))-ε ≤ (seq i).μ.pr ((seq i).reaches ρ false) := by
  have hi : Tendsto J atTop conv := hj.mono_right (budgets.mono fun _ hx => (hp hx).1)
  have hn : Tendsto (fun i => (seq i).μ.distribution (seq i).score) atTop
      (𝓝 (Trial.gaussian P.model.sigma)) := (reference hi hs).normal
  have h₁ := ensures hG hp hj hs hu ht hρ true
  have hg₀ := ensures hG hp hj hs hu ht hρ false
  norm_num [Logic.sgn,Logic.sign] at h₁ hg₀
  have hv := (h.ready.cont u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun i =>
    P.reading_unit (J i)⟩)
  have ha : prob u - ε/2 < (multivariateGaussian 0 P.model.sigma).real
      {x | 0 < Gauss.lead u x} := by rw [Gauss.costly];linarith
  have hb : 1 - prob u - ε/2 < (multivariateGaussian 0 P.model.sigma).real
      {x | 0 < -Gauss.lead u x} := by rw [Gauss.returns h.ready.positive hu];linarith
  filter_upwards [Gauss.sign_lower hn (Gauss.lead_cont _) h₁ ha,
    Gauss.sign_lower hn (Gauss.lead_cont _).neg hg₀ hb,
    hv.eventually_lt_const (show prob u < prob u+ε/2 by linarith),
    hv.eventually_const_lt (show prob u-ε/2 < prob u by linarith)] with i hl hr ht' hu'
  simp only [Function.comp_apply] at ht' hu'
  constructor <;> linarith only [hl,hr,ht',hu']

def Selected {P : Plant S} {η r : ℝ} (h : P.Experiment η r) (b : Budget) (D ρ ε : ℝ) :=
  ∀ H : Post P b, H.Valid h D →
    P.model.selectProb (P.reading b)-ε ≤ H.μ.pr (H.reaches ρ true) ∧
    1-P.model.selectProb (P.reading b)-ε ≤ H.μ.pr (H.reaches ρ false)

theorem Experiment.selection (h : P.Experiment η r) (hg : IsCompact G)
    (hp : G ⊆ P.model.regularQuotas) (hρ : 0 < ρ) (he : 0 < ε) (D : ℝ) :
    ∀ᶠ b in budgets G, Selected h b D ρ ε := by
  rw [← uniformLarge_iff]
  unfold uniformLarge
  by_contra! hn
  choose J hN hG hJ using hn
  have ht : Tendsto J atTop (budgets G) := tendsto_inf.mpr
    ⟨tendsto_comap_iff.mpr (tendsto_atTop_mono hN tendsto_id),
      tendsto_principal.mpr (.of_forall hG)⟩
  have hf : ∀ i, ∃ H : Post P (J i), H.Valid h D ∧ ¬
      (prob (P.reading (J i))-ε ≤ H.μ.pr (H.reaches ρ true) ∧
       1-prob (P.reading (J i))-ε ≤ H.μ.pr (H.reaches ρ false)) := by
    intro i
    obtain ⟨H,hH⟩ := not_forall.mp (hJ i)
    exact ⟨H,not_imp.mp hH⟩
  choose seq hv hn' using hf
  obtain ⟨u,hu,s,hs,he'⟩ := isCompact_Icc.tendsto_subseq (x := fun i => P.reading (J i))
    (fun i => P.reading_unit _)
  obtain ⟨i,hi⟩ := (lower (seq := fun i => seq (s i)) hg hp (ht.comp hs.tendsto_atTop)
    (.of_forall fun i => hv _) hu he' hρ he).exists
  exact hn' (s i) hi

end Plant
end Calendar
end Competing
