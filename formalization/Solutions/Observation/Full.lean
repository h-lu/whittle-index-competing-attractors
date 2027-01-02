module
public import Solutions.Observation.States

/-! Cross the actual lower controller capacity on full marker dates, and exclude contributions from slots that are not routed. -/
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

structure Measured (U : Logic.Table I) (w δ ε : ℚ) (θ : Trim U.circuit.n) (q : ℝ)
    (y : ℕ → ℝ) (x e : ℕ → Space U.circuit.n) (T : ℕ) (η : ℝ) : Prop
    extends Physical U w δ ε θ q y x e where
  tight : ∀ t, 0 < t → t ≤ T → ∀ i,
    Signal.Close (U.circuit.layout.board w δ) ε θ q x t i η
  cap : ∀ t, 0 < t → t ≤ T →
    ((U.circuit.layout.board w δ).apparatus ε θ).capacity (x t) ≤ 1 + (δ:ℝ)/2

theorem Physical.measured (h : Physical U w δ ε θ q₀ y x e)
    (hw : ∀ t, 0 < t → t ≤ T → ‖e t‖ ≤ τ)
    (ht : τ/(ε:ℝ) ≤ D/4) (hg : Signal.gain B ε * τ ≤ η) :
    Measured U w δ ε θ q₀ y x e T η := by
  refine ⟨h,?_,?_⟩
  · intro t h₁ h₂ i
    have hh := h.path.close h₁ (Signal.Ball.zero (hw t h₁ h₂)) i
    exact ⟨hh.hi.trans hg,hh.lo.trans hg⟩
  intro t h₁ h₂
  have hh := h.path.widths_close h₁ (Signal.Ball.zero (hw t h₁ h₂))
  have hc := (abs_le.mp (hh (c1 (2*nn)))).2
  have hd := (abs_le.mp (hh (c2 (2*nn)))).2
  simp only [comp_apply,Board.w,Board.width₁,Board.width₂] at hc hd
  push_cast at hc hd
  rw [Hardware.capacity]
  linarith

theorem Prefix.overflow (f : Prefix U w δ β y T a b η m) (hk : startBy δ ≤ k) (hu : k ≤ m) :
    1+D/2 ≤ -y (k*L) := by
  have hl : 8002 ≤ k := by unfold startBy at hk;omega
  have hb := prior_bound (hu.trans f.within) f.horizon
  have ht : 2*S ≤ k*L := length_of (by omega)
  have hw := f.course.marker ht (by omega) (mod_pair _ _)
  have he : k*L-L = (k-1)*L := by rw [Nat.sub_mul,one_mul]
  have hv := (f.unmuted (by omega : 6000 ≤ k-1) (by omega)).fire.out
  dsimp only at hv;rw [he,hv] at hw
  have hh : 1 ≤ Calendar.mean nn v (k*L) := lower (by omega : 4000 ≤ k) fun j hj hj' =>
    (f.full (by unfold startBy at hk;omega : 6001+wait δ ≤ j) (by omega)).ge
  have hh' := mul_le_mul_of_nonneg_left hh (by linarith [f.course.positive] : 0 ≤ 1+2*D)
  have hx := f.course.absolute (by have := span_pos nn;omega : S < k*L) (by omega)
  linarith [(abs_le.mp hx).2,(abs_le.mp f.course.quota).1,f.course.positive]

namespace Measured
variable (h : Measured U w δ ε θ q₀ y x e T η)
    (f : Prefix U w δ (((U.circuit.layout.board w δ).apparatus ε θ).β q₀) y T a b η m)
include h f

theorem full (ht : startBy δ * L ≤ t) (hu : t < (m+1)*L) (hb : t ≤ T) :
    Signal.Full Ω₀ q₀ x t := by
  have hh : 0 < t := lt_of_lt_of_le (Nat.mul_pos
    (by unfold startBy;omega) (length_pos _)) ht
  rw [Signal.Full,← comp_apply (f := (Ω₀).y q₀) (g := x),h.observed]
  split
  next he =>
    obtain ⟨k,rfl⟩ := origin (show t ≡ 0 [MOD L] by simpa [Nat.ModEq])
    exact (h.cap _ hh hb).trans (f.overflow (Nat.le_of_mul_le_mul_right ht (length_pos _))
      (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hu (by omega))))
  next he =>
    apply quiet
    by_contra hn
    exact he (by simpa [Nat.ModEq] using f.single t hb ((activity_unit ..).1.lt_of_ne (Ne.symm hn)))

theorem excluded (ht : 0 < t) (hb : t ≤ T) (hy : y t < 81/10) (i) :
    (Dₜ) t i = 0 := by
  apply (h.tight _ ht hb i).off (div_nonneg (h.path.nonneg ..) h.path.built.valid.lam.le)
  rw [h.observed,Board.raw,div_le_iff₀ h.path.built.valid.lam]
  change _ ≤ -η*(w:ℝ)
  nlinarith [f.course.width,f.small,f.course.small,f.course.height i]

end Measured

end Relay
end Calendar
end Competing
