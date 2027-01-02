module
public import Solutions.Play.Price
public import Solutions.Timing.Log

/-! Use the tilted law to lower-bound arrival, allowing for failure of the launch on the original law only. -/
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

variable {C K : ℝ}
local notation "D₁" => ((2*Timing.unit r₀:ℕ):ℝ)
local notation "λ₁" => (P.U.coeff d (P.U.receiver d false):ℝ)
local notation "sum₁" => C*(stage₀)*√n₀
local notation "unit₁" => sum₁/(k₀:ℝ)
local notation "size₁" => M₁*C*(stage₀)*sp
local notation "wide" => M₁*(R+C)+1
local notation "price₁" => P.durationFactor*(2/c)*C^2*D₁/λ₁^2
local notation "stay" => fun t => Timed.mark (Timed.fixed S.cycles P.delay d t)
local notation "mass₁" => Timed.mass (stay) (n₀/2) (3*n₀/4)

local notation "path₁" => drive k₀ (sum₁)
local notation "push₁" => Signal.impulse P.U d (path₁)
local notation "move₁" => Signal.drift (path₁) d
local notation "fit" => P.within b R (move₁) z

variable {H : Post P b}
local notation "ev" => fun w => ¬ P.racing b (X w) ∨ P.landed b ρ d (X w)
local notation "coin" => Timing.fee K b.N
local notation "forced₁" => fun w => P.within b R (move₁) (X w)


theorem Test.half (ht : P.Test b ρ 1 (wide) α n) (he : Early h b α n (1/4))
    (hd : P.bounded D) (hr : 0 < R) (hl : bound₁ ≤ 1/8)
    (ha : 0 < C) (hC : 16*(4+2*M₁*R) ≤ M₁*C)
    (hg : cap ≤ sp) (hf : stage₀ ≤ Timing.root k₀) (hm : (n₀:ℝ) ≤ 16*(stage₀)*mass₁)
    (hx : day) (hc : Margin h.scene.legal c) (hv : ∀ i, |push₁ i/√b.N| ≤ c) :
    1/2 ≤ (tilt hx hc hv).law.pr (ev) := by
  let ν := (tilt hx hc hv).law
  have hu := he.tilted hx hc hv ht.enough (fun i hi =>
    Signal.silent_impulse (s := k₀) (fun _ h => drive_before _ h) hi)
  have hr' := ht.tilt_max (h := h) hx hd hr hc hv
  have hn : ν.pr (fun w => ¬ (ev) w) ≤ ν.pr (fun w => ¬ (won) w) +
      ν.pr (fun w => ¬ (forced₁) w) := by
    apply ν.cover
    intro w hw
    by_cases h₁ : (won) w
    · right
      intro h₂
      exact hw (or_iff_not_imp_left.mpr fun h₃ =>
        ht.win (not_not.mp h₃) h₁ (ht.forced ha hr h₂ hg hf hm hC))
    exact Or.inl h₁
  rw [Chance.compl] at hn
  unfold ν at hn
  linarith only [hu,hr',hn,hl]

theorem Test.pay (ht : P.Test b ρ 1 (wide) α n) (he : Early h b α n (1/4))
    (hd : P.bounded D) (hr : 0 < R) (hl : bound₁ ≤ 1/8)
    (ha : 0 < C) (hC : 16*(4+2*M₁*R) ≤ M₁*C)
    (hg : cap ≤ sp) (hf : stage₀ ≤ Timing.root k₀) (hm : (n₀:ℝ) ≤ 16*(stage₀)*mass₁)
    (hx : day) (hp : 0 < c) (hc : Margin h.scene.legal c) (hv : ∀ i, |push₁ i/√b.N| ≤ c)
    (hK : price₁ ≤ K) : 1/4 * coin ≤ μ.pr (ev) := by
  have hh := ht.half he hd hr hl ha hC hg hf hm hx hc hv
  refine le_trans ?_ (Innovation.pay hx hc hv (fun i _ => drive_bound ha i) hh)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Timing.fee,exp_le_exp,neg_mul,neg_le_neg_iff]
  exact (ht.drive_price C hp).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

theorem fee_discount {N : ℕ} (K : ℝ) : Timing.fee (K+1) N ≤ (1/8)*Timing.fee K N := by
  let x := ((stage N:ℝ)+3)^2
  have ht : 8 ≤ exp x :=
    le_trans (by unfold x;nlinarith [Nat.cast_nonneg (α := ℝ) (stage N)]) (add_one_le_exp x)
  have hd : exp (-x) ≤ 1/8 := by rw [exp_neg,← one_div];exact one_div_le_one_div_of_le (by norm_num) ht
  change exp (-(K+1)*x) ≤ _ * exp (-K*x)
  rw [show -(K+1)*x = -x + -K*x by ring,exp_add]
  exact mul_le_mul_of_nonneg_right hd (exp_pos _).le

theorem fee_mono {N : ℕ} (h : K ≤ C) : Timing.fee C N ≤ Timing.fee K N :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

theorem Ready.rare (h : P.Ready) (D : ℝ) (hk : 0 < K) :
    ∀ᶠ b in conv, D/b.N + P.discarded b.N ≤ 1/8*Timing.fee K b.N := by
  filter_upwards [h.discard K (by norm_num : (0:ℝ) < 1/16),
    (budgets.grow _).eventually (Timing.absorb hk (show 0 < 16*|D|+1 by positivity))] with b hd hh
  have hm : 16*D/b.N ≤ Timing.fee K b.N :=
    (div_le_div_of_nonneg_right (by linarith [le_abs_self D]) (Nat.cast_nonneg b.N)).trans hh
  rw [mul_div_assoc] at hm
  linarith only [hm,hd]

theorem Post.Valid.paid (hh : H.Valid h D)
    (hs : 1/4 * coin ≤ H.μ.pr (fun w => ¬ H.racing w ∨ H.reaches ρ d w))
    (hr : D/b.N + P.discarded b.N ≤ 1/8*coin) :
    Timing.fee (K+1) b.N ≤ H.μ.pr (H.reaches ρ d) := by
  have he := hs.trans (H.μ.either _ _)
  exact (fee_discount K).trans (by linarith only [he,hh.rare,hr])

theorem Experiment.side (h : P.Experiment η r) (hρ : 0 < ρ) (F : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b in conv, ∀ H : Post P b, H.Valid h F →
      Timing.fee K b.N ≤ H.μ.pr (H.reaches ρ d) := by
  obtain ⟨D,hd⟩ := P.bounded_by
  obtain ⟨R,hr,hl⟩ := P.choose_max D (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨c,hp,hc⟩ := room h.scene.legal
  obtain ⟨α,ha,n,he⟩ := h.early (by norm_num : (0:ℝ) < 1/4)
  have hh := h.ready.mult
  let C := 16*(4+2*P.multiplier*R)/P.multiplier
  have ht : 0 < C := by unfold C;positivity
  have hC : 16*(4+2*P.multiplier*R) ≤ P.multiplier*C := (mul_div_cancel₀ _ hh.ne').symm.le
  let K := max (P.durationFactor*(2/c)*C^2*D₁/λ₁^2) 1
  have hk : 0 < K := zero_lt_one.trans_le (le_max_right ..)
  have hu : 0 < P.multiplier*(R+C)+1 := by positivity
  have hm := Timed.common_fixed (4*Timing.unit r₀) P.delay
    (lt_of_lt_of_le (by decide : 0 < 8) S.cycles_size)
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [he,h.ready.rare F hk,h.ready.test hρ zero_lt_one hu ha n,
    h.ready.drive_room (d := d) ht hp,P.cap_small zero_lt_one,
    (budgets.grow _).eventually (Timing.tiny (exp_large S) 1),
    (budgets.grow _).eventually (stage_limit.eventually hm)] with b hw hn hs hv hg hf hj
  intro H hH
  rw [one_mul] at hf hg
  exact hH.paid (hs.pay hw hd hr hl ht hC hg hf (hj _ hs.grid d)
    hH.follows hp hc hv (le_max_left _ _)) hn

theorem Experiment.both (h : P.Experiment η r) (hρ : 0 < ρ) (F : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b in conv, ∀ H : Post P b, H.Valid h F →
      ∀ d, Timing.fee K b.N ≤ H.μ.pr (H.reaches ρ d) := by
  obtain ⟨A,ha,hu⟩ := h.side (d := true) hρ F
  obtain ⟨B,_,hv⟩ := h.side (d := false) hρ F
  refine ⟨max A B,ha.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hu,hv] with b hl hr H hh d
  cases d
  · exact (fee_mono (le_max_right _ _)).trans (hr H hh)
  exact (fee_mono (le_max_left _ _)).trans (hl H hh)

end Plant
end Calendar
end Competing
