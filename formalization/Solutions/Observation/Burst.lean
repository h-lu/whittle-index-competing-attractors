module
public import Solutions.Observation.Trigger

/-! A successful trial in the observed empirical path produces a rising pulse for every relevant pre-decision prefix. -/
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

local notation "m₀" => Circuit.avg C
local notation "δ₀" => fun k => disturbance U w δ β₀ y (k*L)
local notation "Rx" => fun k i => R*U.inputRow ((A) k) i clock

open Innovation.Trials
variable {α : ℝ} {N k₀ n₀ i₀ a₀ : ℕ} {p₀ : Budget}
local notation "cost" => Signal.allowance B ε θ / (w:ℝ)
local notation "sd" => Timing.σ p₀.N
local notation "y₀" => (Hardware.y Ω₀ q₀) ∘ x
local notation "pulseAt" => target a₀ i₀
local notation "sa" => (1+|cost| * α)
local notation "send₀" => 8*sa*(ε:ℝ)*w
local notation "reached" => success (m := 2*nn) (p := memory nn) p₀ e
local notation "win₀" => Innovation.Trials.block (m := 2*nn) (p := memory nn) p₀ e
local notation "tail₀" => Innovation.calm (m := 2*nn) (p := memory nn) p₀ e


theorem Physical.noise (h : Physical U w δ ε θ q₀ y x e)
    {f : ℕ → ℝ} (ht : S < t) (hc : Signal.Local e f η t) :
    |Board.residual B β₀ v y t / w - f t/ε/w| ≤ cost * η := by
  have hh := h.path.residual ht hc
  have hw : 0 < (w:ℝ) := h.path.built.valid.lam
  rw [← sub_div,abs_div,abs_of_pos hw,div_mul_eq_mul_div]
  rw [← h.observed]
  exact div_le_div_of_nonneg_right hh hw.le

theorem Physical.burst (h : Physical U w δ ε θ q₀ y x e)
    (hh : win₀ a₀ L (send₀) α i₀)
    (hc : tail₀ (base a₀ (i₀+1)*L) L (k₀-base a₀ (i₀+1)) α)
    (hb : 1 ≤ α) (hs : base a₀ (i₀+1) + Timing.half k₀ ≤ k₀)
    (hp : (k₀:ℝ) ≤ 2^Timing.half k₀)
    (hv : ∀ t, t ≤ (b+1)*L → ‖e t‖ ≤ Timing.error p₀.N k₀)
    (ht : pulseAt ≤ k+1) (hu : k ≤ b) (i : Fin nn) :
    |(δ₀) k i - (if k = pulseAt then 8*(sa*sd) else 0)| ≤ sa*sd*2^(k-pulseAt) := by
  have hσ := Timing.sigma_pos p₀.N_pos
  have hw : 0 < (w:ℝ) := h.path.built.valid.lam
  have he := h.path.pos
  have ht' : base a₀ i₀ * L + S ≤ k*L := by
    rw [span,← add_mul];exact Nat.mul_le_mul_right _ (by unfold target at ht;omega)
  have hl := slot_pos i
  have hr := period_lt i.succ
  have hu' : k*L+slot i.succ ≤ (k+1)*L := by rw [Nat.succ_mul];omega
  have hv' := h.noise (t := k*L+slot i.succ) (by omega)
    (η := α*sd*2^(k-pulseAt)) (f := aim pulseAt L (send₀*sd)) (by
      intro u hl hu
      exact interval hh hc hb hs hp (length_pos _) (by omega) (hl.trans hu')
        (hv u (hl.trans (hu'.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ ‹k ≤ b›))))))
  rw [aim_at _ hl hr.le] at hv'
  have hh' : (if k = pulseAt then send₀*sd else 0) / ε / w =
      if k = pulseAt then 8*(sa*sd) else 0 := by
    split
    · field_simp
    simp
  rw [hh'] at hv'
  refine hv'.trans ?_
  have h₁ : cost*α ≤ sa :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith : 0 ≤ α)).trans
      (le_add_of_nonneg_left zero_le_one)
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ sd*2^(k-pulseAt))]

theorem Physical.pulse (h : Physical U w δ ε θ q₀ y x e)
    (f : Prefix U w δ β₀ y T a b η m)
    (hw : reached a₀ L (send₀) α n₀ k₀)
    (hb : 1 ≤ α) (hs : base a₀ n₀ + Timing.half k₀ ≤ k₀)
    (hp : (k₀:ℝ) ≤ 2^Timing.half k₀)
    (hv : ∀ t, t ≤ (b+1)*L → ‖e t‖ ≤ Timing.error p₀.N k₀)
    (ha : startBy δ ≤ a₀) (hm : base a₀ n₀ ≤ m) (hu : 6*(sa*sd) ≤ 1) :
    ∃ s, a < s ∧ s ≤ base a₀ n₀ ∧ Pulse U w δ y s m (6*(sa*sd)) := by
  obtain ⟨i₀,hi,hh,hc⟩ := hw
  have hl := f.late
  have ht := base_mono a₀ (show i₀+1 ≤ n₀ from hi)
  have hs' : base a₀ (i₀+1) + Timing.half k₀ ≤ k₀ := by omega
  rw [base_next] at ht
  have h₁ : a+2 ≤ target a₀ i₀ := by unfold target base;omega
  have hσ := Timing.sigma_pos p₀.N_pos
  have hα : 0 < α := by linarith
  refine ⟨target a₀ i₀,by omega,by omega,f.trigger h₁ (by omega) (by positivity) hu ?_⟩
  exact fun k hk hu => h.burst hh hc hb hs' hp hv hk (hu.trans f.within)

end Relay
end Calendar
end Competing
