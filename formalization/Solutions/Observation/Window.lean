module
public import Solutions.Observation.Bias
public import Solutions.Observation.Convert
public import Solutions.Relay.Pass

/-! The two comparisons can share the same deterministic window. The clock and the difference are controlled up to every possible first passage. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Function
namespace Calendar
open Logic Logic.Gate
namespace Relay
variable {I : Type} [Fintype I] {U : Logic.Table I} {n s t k l r u a b j T : ℕ}
  {w δ : ℚ} {β η : ℝ} {y : ℕ → ℝ} {i : Fin U.circuit.n}
  {g : Gate I}


local notation "C" => U.circuit
local notation "nn" => U.circuit.n
local notation "B" => U.circuit.layout.board w δ
local notation "L" => period nn
local notation "H" => half nn
local notation "S" => span nn
local notation "D" => (δ:ℝ)
local notation "v" => Signal.activity y
local notation "G" => Board.gates B y
local notation "O" => rows G

local notation "F" => Fin U.circuit.n → ℝ
local notation "Z" => fun t i => Board.raw B i (y (t+slot i.succ))
variable {p q z : Fin U.circuit.n → ℝ}

local notation "A" => fun j : ℕ => rows G (j*L)
local notation "Zₗ" => fun j : ℕ => pre U w δ y (j*L)
local notation "ℳ" => fun j : ℕ => Signal.activity y (j*L)
local notation "Δ" => fun j : ℕ => disturbance U w δ β y (j*L)

variable {ε : ℚ} {θ : Trim U.circuit.n} {q₀ τ : ℝ} {m : ℕ}
  {x e : ℕ → Space U.circuit.n} {d : Bool}
local notation "Ω₀" => Board.apparatus B ε θ
local notation "β₀" => Hardware.β Ω₀ q₀
local notation "Dₜ" => Signal.readings B ε θ q₀ x
local notation "Aₜ" => fun k : ℕ => rows Dₜ (k*L)

variable {c : Bool} {u₁ : ℝ}
local notation "ρ₀" => ((ε:ℝ)*w)⁻¹
local notation "K" => settledFrom δ r
local notation "W" => fun j d => ((ε:ℝ)*w)⁻¹ * Signal.running B ε θ U.coeff d e (j+1)
local notation "R" => (U.R:ℝ)
local notation "uₖ" => fun k d => Signal.u U d ((A) k)
local notation "tₖ" => fun k d => tval U ((A) k) d

open Machine
local notation "P₀" => prefixFee U w δ ε θ r
local notation "P₁" => stepFee U w δ ε θ r
local notation "V" => sample U w δ y r
local notation "gₖ" => fun k d => gval U ((A) (k+1)) d
local notation "arg" => deviceInput w β₀
local notation "pass" => Timed.Holds r (offset δ+3) arg


structure Window (U : Logic.Table I) (δ : ℚ) (η : ℝ) (n j l b h₀ : ℕ)
    (μ ξ γ M : ℝ) : Prop extends Limits U η (n+1) j l ξ γ where
  cap : 2*b*M + 21*η ≤ γ
  steady : 2*((l:ℝ)-n)*M + 21*η ≤ ξ
  norm : 0 ≤ M
  last : h₀ ≤ j
  opening : ξ + 23*η + factor δ * decay j ≤ min 1 (μ/2*(U.R:ℝ)^(j-h₀))

variable {h₀ : ℕ} {μ ξ γ M : ℝ}

theorem Window.clock (hw : Window U δ η n j l b h₀ μ ξ γ M)
    (f : Prefix U w δ β y T a b η m) (ht : a+18 ≤ n+1)
    (hp : Pulse U w δ y s m μ) (hs : a < s) (hl : s ≤ h₀)
    (hk : j ≤ k) (hu : k ≤ m) :
    ξ + 21*η ≤ balance U ((A) k) := by
  have hh := hw.order
  have hv := hw.last
  have hμ := hp.pos
  have hr : 1 ≤ R := by linarith [f.gains.rate]
  have ha := (f.amplify hp hs (by omega : s ≤ k) hu).mean
  have hd := (f.weight_upper (by omega : a+5 ≤ k) hu).mean
  have hc := hw.opening.trans ((min_le_min le_rfl
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : j-h₀ ≤ k-s)) (by positivity : 0 ≤ μ/2)).trans
      (le_add_of_nonneg_right (show 0 ≤ μ/2*2^(k-s) by positivity)))).trans ha)
  have hf := mul_le_mul_of_nonneg_left (decay_anti hk) (factor_pos δ).le
  rw [balance];linarith only [hc,hd,hf]

local notation "A₁" => fun j d => |V j d|-|V j (!d)|
local notation "fe" => P₁*η

theorem signed_sample (hk : K < k) (d : Bool) :
    sgn d * difference U ((A) (k+1)) = (A₁) k d := by
  cases d <;> norm_num [sample,hk,difference,sgn,sign]

theorem Window.contest (hw : Window U δ η n j l b h₀ μ ξ γ M)
    (f : Prefix U w δ β₀ y T a b η m) (ht : K < n) (ha : a+18 ≤ n+1)
    (hp : j ≤ m → ∃ s, a < s ∧ s ≤ h₀ ∧ Pulse U w δ y s m μ)
    (hc : Comparison r (offset δ+3) m arg (W) (V) (fe))
    (hx : ∀ i, i < b → ∀ d, |(W) i d| ≤ M-(fe))
    (hh : n+1 ≤ m → 2*ξ ≤ (A₁) n d) :
    Contest U w δ β₀ y T a b η m (n+1) j l d ξ γ := by
  have hb := f.within
  have hm := hw.norm
  refine ⟨f,hw.toLimits,ha,?_,?_,?_⟩
  · rintro (_|k) hn hu
    · omega
    have hg (c : Bool) : |V k c| ≤ b*M := by
      have he := hc.cap hu (fun i hi => hx i (by omega) c)
      rw [sub_add_cancel] at he
      exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hm)
    have hl := hg true
    have hr := hg false
    rw [sample,ite_eq_left (by omega : K < k)] at hl hr
    rw [difference]
    apply le_trans _ hw.cap
    apply add_le_add_left
    rw [abs_le]
    constructor <;> linarith only [hl,hr,abs_nonneg ((tₖ) (k+1) true),abs_nonneg ((tₖ) (k+1) false)]
  · rintro (_|k) hn hl hu
    · omega
    have hs := hc.stable d (by omega : n ≤ k) hu (fun i hi => hx i (by omega))
    rw [sub_add_cancel] at hs
    rw [signed_sample (by omega : K < k)]
    have hg := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ l by omega)) hm
    linarith only [hs,hg,hh (by omega),hw.steady]
  intro k hk hu
  obtain ⟨s,hs,hl,hq⟩ := hp (hk.trans hu)
  exact hw.clock f ha hq hs hl hk hu

theorem Window.resolve (hw : Window U δ η n j l b h₀ μ ξ γ M)
    (h : Measured U w δ ε θ q₀ y x e T η) (f : Race U w δ β₀ y T a b η)
    (hr : Reader U r) (he : AccurateThrough U η b) (hm : Margin η b)
    (hv : ∀ i, i ≤ (b+1)*L → ‖e i‖ ≤ η)
    (ht : K < n) (hu : l ≤ u) (hb : u+9 ≤ b) (hg : 1 ≤ γ*(U.S:ℝ)^(u-l))
    (hp : ∀ m, j ≤ m → Prefix U w δ β₀ y T a b η m →
      ∃ s, a < s ∧ s ≤ h₀ ∧ Pulse U w δ y s m μ)
    (hx : ∀ i, i < b → ∀ d, |(W) i d| ≤ M-(fe))
    (hh : ∀ m, n+1 ≤ m → Comparison r (offset δ+3) m arg (W) (V) (fe) → 2*ξ ≤ (A₁) n d) :
    ∃ m, m ≤ u+3 ∧ Decision U w δ β₀ y T a b η m d := by
  have hl := f.late
  have h₁ := f.early
  have h₂ := hw.order
  have h₃ := hw.after
  have h₄ := settled_after δ r
  refine f.resolve (x := ξ) (n := n+1) (j := j) (by omega) hb hu hg ?_
  intro m _ _ hf
  have hc := h.compare hf hr he hm hv
  exact hw.contest hf ht (by omega) (fun hj => hp m hj hf) hc hx (fun hn => hh m hn hc)

end Relay
end Calendar
end Competing
