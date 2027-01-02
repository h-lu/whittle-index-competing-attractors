module
public import Solutions.Observation.Sample

/-! On each pre-decision path the signed final rows, sampled with one period of delay, satisfy the same two-coordinate comparison. -/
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

namespace Measured
variable (h : Measured U w δ ε θ q₀ y x e T η)
    (f : Prefix U w δ (((U.circuit.layout.board w δ).apparatus ε θ).β q₀) y T a b η m)
include h f


theorem compare (ha : Reader U r) (he : AccurateThrough U η b) (hm : Margin η b)
    (hv : ∀ i, i ≤ (b+1)*L → ‖e i‖ ≤ η) :
    Comparison r (offset δ+3) m arg (W) (V) (P₁*η) := by
  have hp := f.pos
  have hh := step_fee (r := r) h.path
  have hn := mul_nonneg hh.2 hp.le
  have hb := f.within
  have hi := f.early
  have hl := f.late
  have h₀ := settled_after δ r
  refine ⟨by intro d;simp [sample],hn,?_,?_⟩
  · intro k hu d
    rcases lt_or_ge k K with hk|hk
    · rw [sample,sample,ite_eq_right (by omega : ¬ K < k+1),ite_eq_right (by omega : ¬ K < k)]
      constructor <;> linarith only [hn,min_le_left 0 ((W) k d),le_max_left 0 ((W) k d)]
    have hs := f.sample_step hk hu hm d
    have hu' := abs_le.mp (h.centered f hk (by omega) hm hv d)
    have hg := (f.on (by omega : a < k) (by omega)).partial_step d
    change min 0 ((uₖ) k d)-2*η ≤ (gₖ) k d ∧
      (gₖ) k d ≤ max 0 ((uₖ) k d)+2*η at hg
    have h₁ : min 0 ((W) k d) - P₀*η ≤ min 0 ((uₖ) k d) :=
      le_min (sub_nonpos.mpr ((min_le_left ..).trans (mul_nonneg hh.1 hp.le))) (by
        linarith only [hu'.1,min_le_right 0 ((W) k d)])
    have h₂ : max 0 ((uₖ) k d) ≤ max 0 ((W) k d) + P₀*η :=
      max_le (add_nonneg (le_max_left ..) (mul_nonneg hh.1 hp.le)) (by
        linarith only [hu'.2,le_max_right 0 ((W) k d)])
    unfold stepFee
    constructor <;> linarith only [h₁,h₂,hg.1,hg.2,(abs_le.mp hs).1,(abs_le.mp hs).2]
  intro k hu c ht d
  rcases lt_or_ge k K with hk|hk
  · rw [sample,sample,ite_eq_right (by omega : ¬ K < k+1),ite_eq_right (by omega : ¬ K < k),
      sub_self,zero_sub,abs_neg]
    split
    · have hf := start_cost (d := d) h.path hk.le fun i hi =>
        hv i (hi.trans (Nat.mul_le_mul_right _ (by omega)))
      have hw : 0 < (ε:ℝ) := h.path.pos
      have hs : 0 < (w:ℝ) := h.path.built.valid.lam
      have h₁ := (le_add_of_nonneg_right (by positivity)).trans hf
      unfold stepFee
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
      linarith only [Nat.cast_nonneg (α := ℝ) K,sq_nonneg ((K:ℝ)+1)]
    rwa [abs_zero]
  have hs := abs_le.mp (f.sample_step hk hu hm d)
  have hu' := abs_le.mp (h.centered f hk (by omega) hm hv d)
  have hg := f.certain ha he (hm.earlier hp.le (by omega : k ≤ b))
    ((settled_program δ r).trans hk) (by omega) ht
  rw [abs_le]
  unfold stepFee
  split
  · subst d;constructor <;> linarith only [hs.1,hs.2,hu'.1,hu'.2,
      (abs_le.mp hg.1).1,(abs_le.mp hg.1).2]
  rename_i hne
  have hcd : d = !c := by cases c <;> cases d <;> first | rfl | contradiction
  subst d
  constructor <;> linarith only [hs.1,hs.2,(abs_le.mp hg.2).1,(abs_le.mp hg.2).2,
    mul_nonneg hh.1 hp.le]

end Measured

end Relay
end Calendar
end Competing
