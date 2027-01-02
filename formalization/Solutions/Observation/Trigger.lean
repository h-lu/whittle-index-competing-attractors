module
public import Solutions.Observation.Window
public import Solutions.Strike.Buffer

/-! Deterministic clock trigger from one period of reservoir input and controlled later errors, retaining the previous input term. -/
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


theorem Prefix.clock_exact (f : Prefix U w δ β y T a b η m)
    (hk : a < k) (hu : k < m) (hi : (C).group i = clock)
    (hd : ∀ z, (C).group z = input → |(Δ) k z| ≤ τ) :
    |(Zₗ) (k+1) i - (Rx) k i - (Δ) (k+1) i| ≤ τ := by
  have he := f.early
  have ht := prior_bound (show k+1 ≤ b from hu.trans_le f.within) f.horizon
  have ht' := prior_bound (hu.le.trans f.within) f.horizon
  have hh := f.course.next_pre f.single (by omega : 4000 ≤ k) ht
    (f.course.hot (by omega) (f.heat (by omega) hu))
    (by simp [hi,internal] : internal ((C).group i))
  have hw := f.course.average_input f.single (by omega : 4000 ≤ k) ht'
    (f.course.hot (by omega) (f.heat (by omega) hu.le)) hd
  rw [Logic.Table.net_eq,hi,Logic.Table.eqn,(f.power_on hk hu.le).fed (by simp),
    (f.unmuted (by omega) hu.le).silent.zero,sub_self,mul_zero,mul_zero,add_zero,add_zero] at hh
  rw [abs_le]
  constructor <;> linarith only [hh,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem Prefix.trigger (f : Prefix U w δ β y T a b η m)
    (hs : a+2 ≤ s) (ht : s ≤ m) (hp : 0 < τ) (hu : 6*τ ≤ 1)
    (hd : ∀ k, s ≤ k+1 → k ≤ m → ∀ i,
      |(Δ) k i - (if k = s then 8*τ else 0)| ≤ τ*2^(k-s)) :
    Pulse U w δ y s m (6*τ) := by
  refine ⟨by positivity,?_,?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    intro i hi
    have hh := f.clock_exact (by omega : a < k) ht hi (τ := τ)
      (by intro z _;simpa using hd k le_rfl (by omega) z)
    have hv := hd (k+1) (by omega) ht i
    rw [ite_eq_left rfl,Nat.sub_self,pow_zero,mul_one] at hv
    have hr : 0 ≤ (Rx) k i :=
      mul_nonneg (by linarith [f.gains.rate]) (Logic.Table.fed_unit (legal _) i clock).1
    exact low_read (t := (Zₗ) (k+1) i) hu
      (by linarith only [hr,(abs_le.mp hh).1,(abs_le.mp hv).1])
  intro k hk hm i hi
  have hl : 1 ≤ (2:ℝ)^(k-s) := one_le_pow₀ (by norm_num)
  have hh := f.clock_exact (by omega : a < k) hm hi (τ := 9*τ*2^(k-s)) (by
    intro z _
    have hw := hd k (by omega) hm.le z
    have hw' := le_mul_of_one_le_right hp.le hl
    split at hw <;> rw [abs_le] <;> constructor <;>
      linarith only [hw',(abs_le.mp hw).1,(abs_le.mp hw).2,hp])
  have hv := hd (k+1) (by omega) hm i
  rw [ite_eq_right (by omega : k+1 ≠ s),sub_zero,
    show k+1-s = k-s+1 by omega,pow_succ] at hv
  rw [show k+1-s = k-s+1 by omega,pow_succ]
  linarith only [(abs_le.mp hh).1,(abs_le.mp hv).1,le_mul_of_one_le_right hp.le hl,hp]

end Relay
end Calendar
end Competing
