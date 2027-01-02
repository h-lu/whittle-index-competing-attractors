module
public import Solutions.Observation.Burst
public import Solutions.Relay.Origin

/-! Small empirical errors furnish the uniform comparison tolerance, a clean single-marker course and a genuine race after a launch. -/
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


def allowance (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) :=
  let B' := U.circuit.layout.board w δ
  1 + 2*|Signal.allowance B' ε θ / (w:ℝ)| + |Signal.gain B' ε|

structure Mild (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (τ : ℝ) : Prop where
  pos : 0 < τ
  gate : τ/(ε:ℝ) ≤ (δ:ℝ)/4
  residual : Signal.allowance (U.circuit.layout.board w δ) ε θ *τ ≤ (δ:ℝ)/40
  small : allowance U w δ ε θ * τ ≤ 1/1000


variable {Y : ℕ → ℝ} {κ : ℝ} {T' : ℕ}
local notation "cost" => Signal.allowance B ε θ / (w:ℝ)
local notation "fee₀" => allowance U w δ ε θ
local notation "adj" => fee₀*τ

theorem allowance_one (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) :
    1 ≤ allowance U w δ ε θ := by
  unfold allowance;dsimp only
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem Mild.bound (h : Mild U w δ ε θ τ) : τ ≤ adj :=
  le_mul_of_one_le_left h.pos.le (allowance_one ..)

theorem Mild.measure (h : Mild U w δ ε θ τ) (f : Physical U w δ ε θ q₀ y x e)
    (hv : ∀ t, t ≤ T → ‖e t‖ ≤ τ) : Measured U w δ ε θ q₀ y x e T (adj) := by
  apply f.measured (fun t _ => hv t) h.gate
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  unfold allowance
  exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

theorem Mild.ordinary (h : Mild U w δ ε θ τ) (f : Physical U w δ ε θ q₀ y x e)
    (hv : ∀ t, t ≤ T → ‖e t‖ ≤ τ) (t : ℕ) (ht : S < t) (hb : t ≤ T) :
    Ordinary B β₀ v y t := by
  have hh := f.path.residual ht (η := τ) (d := fun _ => 0)
    (fun i hi _ => Signal.Ball.zero (hv i (hi.trans hb)))
  simp only [zero_div,sub_zero,f.observed] at hh
  exact hh.trans h.residual

theorem Mild.errors (h : Mild U w δ ε θ τ) (f : Physical U w δ ε θ q₀ y x e)
    (hv : ∀ t, t ≤ T → ‖e t‖ ≤ τ) (hk : 6000 ≤ k) (hb : k*L+H ≤ T) (i : Fin nn) :
    |(δ₀) k i| ≤ adj/2 := by
  have hl := length_of (n := nn) (by omega : 4000 ≤ k)
  have hr := slot_lt i.succ
  have := span_pos nn
  have hh := f.noise (t := k*L+slot i.succ) (by omega) (η := τ) (f := fun _ => 0)
    fun j hj _ => Signal.Ball.zero (hv j (by omega))
  simp only [zero_div,sub_zero] at hh
  have he : 2*cost ≤ fee₀ := by
    unfold allowance;dsimp only
    linarith only [le_abs_self cost,abs_nonneg (Signal.gain B ε)]
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right he h.pos.le])

theorem Mild.course (h : Mild U w δ ε θ τ)
    (f : Physical U w δ ε θ q₀ (atTime Y s) x e)
    (hv : ∀ t, t ≤ T → ‖e t‖ ≤ τ)
    (hf : U.Frame w δ β₀ κ (Signal.activity Y) Y a T' j)
    (ha : Logic.Table.readyAt nn j a ≤ s) (hb : s+T ≤ T') (hr : D ≤ w/20)
    (hl : Empirical.Launch U w δ (Signal.activity Y) Y s) :
    Course U w δ β₀ (atTime Y s) T := by
  refine Origin.course hf ha hb (h.ordinary f hv) hr ?_
  intro t ht _ he
  by_contra hn
  exact he.ne' (hl.other _ (by omega) (by omega)
    (by intro hr;apply hn;exact Nat.ModEq.add_left_cancel' s (by simpa using hr)))

theorem Mild.race (h : Mild U w δ ε θ τ) (f : Physical U w δ ε θ q₀ (atTime Y s) x e)
    (hv : ∀ t, t ≤ (b+1)*L → ‖e t‖ ≤ τ)
    (hf : U.Frame w δ β₀ κ (Signal.activity Y) Y a T' j)
    (ha : Logic.Table.readyAt nn j a ≤ s) (hb : s+(b+1)*L ≤ T') (hr : D ≤ w/20)
    (hl : Empirical.Launch U w δ (Signal.activity Y) Y s)
    (hz : ∀ u, s ≤ u → u < s+l → ¬u ≡ s [MOD L] → Signal.activity Y u = 0)
    (hu : S < l) (ht : startBy δ ≤ b) :
    ∃ a, Race U w δ β₀ (atTime Y s) ((b+1)*L) a b (adj) := by
  have hc := h.course f hv hf ha hb hr hl
  obtain ⟨hs,hm⟩ := started hl
  have hj : b*L+H ≤ (b+1)*L := by rw [Nat.succ_mul];unfold period;omega
  obtain ⟨r,he⟩ := hc.first hs hm (prior_bound ht hj)
  refine ⟨r,hc,?_,hs,hm,he,hj,h.small,h.pos.trans_le h.bound,
    fun k hk hu => h.errors f hv hk (prior_bound hu hj)⟩
  refine Origin.propagate hf ha hb (h.ordinary f hv) (dvd_refl _) ?_
  intro t ht _ he
  by_contra hn
  exact he.ne' (hz _ (by omega) (by omega)
    (by intro hr;apply hn;exact Nat.ModEq.add_left_cancel' s (by simpa using hr)))

end Relay
end Calendar
end Competing
