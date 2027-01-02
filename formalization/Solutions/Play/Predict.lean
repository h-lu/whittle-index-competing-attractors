module
public import Solutions.Play.Ordinary

/-! Away from ties, the Gaussian sign implies the empirical destination except on a set of arbitrarily small probability, for every post-stopping law. -/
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


def Predicts {P : Plant S} {η r : ℝ} (h : P.Experiment η r) (b : Budget)
    (u ρ δ ε : ℝ) :=
  ∀ {Ω : Type} {μ : Chance Ω} {X : Ω → ℕ → Row (2*P.n) (memory P.n) b.N},
    Law h.scene.legal b μ (P.duration b.N) X →
      ∀ d, μ.pr (fun w => δ < Logic.sgn d * Gauss.lead u (P.sample b (X w)) ∧
        P.racing b (X w) ∧ ¬P.landed b ρ d (X w)) ≤ ε

theorem Test.predict (ht : P.Test b ρ A (M₁*R+1) α n) (he : Early h b α n (ε/4))
    (hd : P.bounded D) (hR : 0 < R) (hΛ : 0 < Λ)
    (hb : 3*F*(M₁*R) ≤ A) (hc : M₁*Λ ≤ A)
    (hp : bound₁ ≤ ε/8) (hl : error₁ ≤ ε/8)
    (hr : reg) (hg : cap ≤ sp) (hm : cap ≤ A*sp)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hf : |param-u| ≤ F) :
    Predicts h b u ρ (8*A) ε := by
  intro Ω μ X hx d
  have h₁ := ht.maximum (h := h) hx hd hR
  have h₂ := ht.tracking (h := h) hx hd hr hΛ
  have h₃ := he.trials hx
  have h₄ := μ.either (fun w => ¬P.within b R (fun _ _ => 0) (X w))
    (fun w => ¬P.tracks b Λ (X w))
  have h₅ : 0 ≤ ε := by linarith only [(μ.pos _).trans h₃]
  refine le_trans (μ.cover (q := fun w => ¬P.success b α n (X w))
    (r := fun w => ¬P.within b R (fun _ _ => 0) (X w) ∨ ¬P.tracks b Λ (X w)) ?_)
    (by linarith only [h₁,h₂,h₃,h₄,hp,hl,h₅])
  rintro w ⟨hw,hz,hy⟩
  by_contra! hh
  exact hy (ht.win hz hh.1 (ht.ordinary hR hr hu hf hm hg hb hc hh.2.1 hh.2.2 hw))

theorem Ready.cutoff (h : P.Ready) (hA : 0 < A) (he : 0 < ε) (R D : ℝ) : ∃ Λ : ℝ, 0 < Λ ∧ M₁*Λ ≤ A ∧
      ∃ F : ℝ, 0 < F ∧ 3*F*(M₁*R) ≤ A ∧ (ℓ:ℝ)*(F*D)^2/Λ^2 ≤ ε/8 := by
  have hp := h.mult
  let l := A/M₁
  refine ⟨l,by unfold l;positivity,by unfold l;exact le_of_eq (mul_div_cancel₀ _ hp.ne'),?_⟩
  have h₁ : Tendsto (fun f : ℝ => 3*f*(M₁*R)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun f : ℝ => 3*f*(M₁*R)) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun f : ℝ => (ℓ:ℝ)*(f*D)^2/l^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun f : ℝ => (ℓ:ℝ)*(f*D)^2/l^2) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ f : ℝ in 𝓝[>] 0, 0 < f := self_mem_nhdsWithin
  exact (hh.and ((h₁.eventually (ge_mem_nhds hA)).and
    (h₂.eventually (ge_mem_nhds (by positivity : 0 < ε/8))))).exists

def reading (P : Plant S) (b : Budget) :=
  (Tape.h (programAt (P.model.ξ b.alpha)) (stage b.N):ℝ)

theorem Experiment.predict (h : P.Experiment η r) (hg : IsCompact G)
    (hu : G ⊆ P.model.regularQuotas) (hρ : 0 < ρ) {δ : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ b in budgets G, ∀ u ∈ Set.Icc (0:ℝ) 1,
      |P.reading b-u| ≤ F → Predicts h b u ρ δ ε := by
  let A := δ/8
  have hA : 0 < A := by unfold A;positivity
  obtain ⟨D,hD⟩ := P.bounded_by
  obtain ⟨R,hR,hp⟩ := P.choose_max D (by positivity : 0 < ε/8)
  obtain ⟨Λ,hΛ,hc,F,hF,hb,hl⟩ := h.ready.cutoff hA he R D
  obtain ⟨α,hα,n,hn⟩ := h.early (by positivity : 0 < ε/4)
  have hB : 0 < M₁*R+1 := by have := h.ready.mult;positivity
  have hi : budgets G ≤ conv := budgets.mono fun _ hx => (hu hx).1
  refine ⟨F,hF,?_⟩
  filter_upwards [(h.ready.test hρ hA hB hα n).filter_mono hi,hn.filter_mono hi,
    h.ready.regular hg hu hF,(cap_small P hA).filter_mono hi,
    (cap_small P zero_lt_one).filter_mono hi] with b ht hk hr hm hx
  intro u hu hf
  rw [one_mul] at hx
  have hh : Predicts h b u ρ (8*A) ε := ht.predict hk hD hR hΛ hb hc hp hl hr hx hm hu hf
  rwa [show 8*A = δ by unfold A;ring] at hh

end Plant
end Calendar
end Competing
