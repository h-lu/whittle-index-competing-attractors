module
public import Solutions.Entry.Condition

/-! Small physical errors guarantee fixed-horizon tracking on the labelled population. The quantified start radius and error tolerance are independent of the implemented quota. -/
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

open Background
local notation "frozen₀" => fun _ : ℕ => P.A.π
local notation "field₁" => P.field b.alpha
local notation "target₀" => (P.δ:ℝ)-β₀
local notation "target₁" => P.C.schedule Logic.Table.lit P.w P.δ β₀
local notation "θ₀" => (P.δ:ℝ)/4
local notation "R₀" => Colony.residue P.n 0
local notation "J₁" => half P.n
local notation "R₁" => Colony.residue P.n (half P.n)
local notation "size₁" => Signal.fee (Memory.readTest (m := 2*P.n) (p := memory P.n))
local notation "Z" => Innovation.error Q b (X)
local notation "pt" => fun t => Empirical.point b (X t)

section
variable {m p N : ℕ} {A : Plan m p}

theorem approx {D : Arm N} (hd : D.Stochastic) (a : ℕ) (hr : 0 < ρ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ ρ ∧ ∀ q : ℝ, ∀ x y : ℕ → V N, ‖x 0 - y 0‖ ≤ e →
      (∀ t, y (t+1) = D.fluid q (y t)) →
      (∀ t, t < a → ‖x (t+1) - D.fluid q (x t)‖ ≤ e) →
      ∀ t, t ≤ a → ‖x t - y t‖ ≤ ρ := by
  induction a generalizing ρ with
  | zero =>
    refine ⟨ρ,hr,le_rfl,fun q x y hx _ _ t ht => ?_⟩
    rwa [Nat.eq_zero_of_le_zero ht]
  | succ a ih =>
    let d := (flowL N:ℝ) * N
    have hd' : 0 ≤ d := by unfold d;positivity
    let v := ρ/(1+d)
    have hv : 0 < v := by unfold v;positivity
    have hv' : (1+d)*v = ρ := mul_div_cancel₀ _ (by positivity)
    have hu : v ≤ ρ := by linarith [mul_nonneg hd' hv.le]
    obtain ⟨e,he,hl,hh⟩ := ih hv
    refine ⟨e,he,hl.trans hu,fun q x y hx hy hf t ht => ?_⟩
    have hm := hh q x y hx hy (fun i hi => hf _ (by omega))
    by_cases ht' : t ≤ a
    · exact (hm _ ht').trans hu
    rw [show t = a+1 by omega,hy]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (D.fluid q (x a)) _).trans
      ((add_le_add (hf _ (by omega)) (tv_norm ..)).trans ?_)
    have hf' := Arm.flow_lip hd q (x a) (y a)
    have hh' := mul_le_mul_of_nonneg_left ((tv_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (hm a le_rfl) (Nat.cast_nonneg N))) (flowL_pos N).le
    unfold d at hv'
    linarith only [hv',hl,hf',hh']

open Scale in
theorem short_tail (m p a : ℕ) (hr : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, a * Innovation.tail (size m p) N ρ ≤ Short.unit N ^ 2 := by
  let c := Concentration.rate (size m p)*ρ^2
  have hc : 0 < c := by have := Concentration.rate_pos (size_pos m p);unfold c;positivity
  have hp := (Concentration.bound_pos (size_pos m p)).le
  have hh := ((Upper.const (mul_nonneg (Nat.cast_nonneg a) hp)).mul (Upper.exp (-c))).lt
    (Short.floorUnit.pow 2) (by simp;linarith)
  filter_upwards [hh] with N hn
  rw [minus] at hn
  rw [Innovation.tail,← mul_div_assoc,div_eq_mul_inv,mul_right_comm _ (N:ℝ)]
  exact hn.le
end

theorem Pilot.initial_small (h : P.Pilot η r) (a : ℕ) (hr : 0 < ρ) :
    ∀ᶠ b in conv, ∀ x, (reel h.scene.legal b.N (h.endTime a b)).pr
      (fun z => ¬Small (P.B.table.make P.ε P.θ) b a ρ
        (Empirical.actual (P.B.table.make P.ε P.θ) b x z)) ≤ Short.unit b.N^2 := by
  filter_upwards [(budgets.grow _).eventually (short_tail (2*P.n) (memory P.n) a hr)] with b hb x
  have ht : a ≤ h.endTime a b := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ((Signal.shorten (initial h.scene.legal x) ht).small hr.le).trans hb

theorem read_near {m p : ℕ} {A : Hardware m p} (ha : A.Legal) (q : ℝ)
    {x y : V (size m p)} (hx : ‖x-y‖ ≤ ρ) :
    |A.y q x - A.y q y| ≤ Signal.fee (readTest : Node m p → ℚ)*ρ/A.ε := by
  have hv := (Signal.Ball.zero hx).scan_error
  rw [sub_zero,map_sub] at hv
  rw [Hardware.y,Hardware.y,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ha.eps_real]
  exact div_le_div_of_nonneg_right hv ha.eps_real.le

theorem Ready.closeness (hp : P.Ready) (a : ℕ) (hρ : 0 < ρ) :
    ∃ e : ℝ, 0 < e ∧ e/(P.ε:ℝ) ≤ ρ ∧
    ∀ (b : Budget) (x : Row (2*P.n) (memory P.n) b.N)
    (z : Film (2*P.n) (memory P.n) b.N) (f : ℕ → Space P.n),
      ‖Empirical.point b x - f 0‖ ≤ e →
      Small (P.B.table.make P.ε P.θ) b a e (Empirical.actual (P.B.table.make P.ε P.θ) b x z) →
      Signal.Path P.B P.ε P.θ b.alpha f 0 →
      ∀ t, t ≤ a → |Empirical.y (P.B.table.make P.ε P.θ) b x z t - P.A.y b.alpha (f t)| ≤ ρ := by
  have hr : 0 < (P.ε:ℝ) := hp.built.legal.eps_real
  have hv : 0 ≤ size₁ := Signal.fee_nonneg _
  have ht : 0 < ρ*P.ε / (size₁+1) := by positivity
  have hw : (Q).device.Legal := hp.built.legal
  obtain ⟨e,he,hd,hh⟩ := approx (hw.stochastic 0) a ht
  have hl := (le_div_iff₀ (by positivity)).mp hd
  refine ⟨e,he,(div_le_iff₀ hr).mpr (by linarith [mul_nonneg he.le hv]),?_⟩
  intro b x z f hx hz hf t ht'
  have hb := hh b.alpha (fun t => Empirical.point b (Empirical.actual (Q) b x z t)) f hx
    (fun i => by simpa only [Pi.zero_apply,add_zero] using hf.step i)
    (fun u hu => by
      have hm := hz (u+1) hu
      rw [Innovation.error, Innovation.diff, Innovation.centre] at hm
      exact hm) t ht'
  rw [Empirical.y,Function.comp_apply,← Empirical.reading]
  change _ ≤ ρ
  refine le_trans (read_near hw b.alpha hb) ?_
  change size₁ * (ρ*P.ε/(size₁+1)) / P.ε ≤ ρ
  rw [div_le_iff₀ hr]
  have he' := (div_mul_cancel₀ (ρ*P.ε) (by positivity : size₁+1 ≠ 0))
  linarith only [he',ht]

end Plant
end Calendar
end Competing
