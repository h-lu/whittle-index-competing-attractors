module
public import Solutions.Empirical.Delay
public import Solutions.Island.Bounds
public import Solutions.Window.Silence
public import Solutions.Design.Order

/-! One simultaneous background and reservoir estimate gives the deterministic track, including the finer ordinary error where needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Function
open scoped Classical
namespace Competing

open Memory Memory.Node Colony
open Background
namespace Empirical
variable {m p N K t u : ℕ} {P : Plan m p}

variable {b : Budget} {η : ℝ}

open Calendar
variable {n a d T : ℕ} {κ : ℝ} {B : Board n} {ε : ℚ} {θ : Trim n}
  {x : Row (2*n) (memory n) b.N}
  {z : Film (2*n) (memory n) b.N}
local notation "A" => B.table.make ε θ
local notation "D" => (B.δ:ℝ)
local notation "β₀" => Hardware.β (B.apparatus ε θ) b.alpha
local notation "X" => actual A b x z
local notation "Vₜ" => v A b x z
local notation "Yₜ" => y A b x z

def weight (n : ℕ) := sizeError (2*n) (memory n)
theorem weight_one (n) : 1 ≤ weight n := one ..

def calm (P : Plan m p) (κ η : ℝ) (T : ℕ) (z : Film m p N) :=
  Good P η T z ∧ ∀ t, 0 < t → t ≤ T → |Z P z t| ≤ κ

structure Run (B : Board n) (ε : ℚ) (θ : Trim n) (κ η : ℝ)
    (b : Budget) (T : ℕ) (z : Film (2*n) (memory n) b.N) : Prop where
  fit : Island.Fit B ε θ b.N b.K η
  small : weight n * η ≤ (B.δ:ℝ)/1000
  kappa : (B.δ:ℝ) ≤ κ
  stable : Stable B (2*κ) (precision n:ℝ) (Calendar.count n)
  narrow : Narrow B (2*κ) (rounds B.lam)
  height : ∀ i, 82/10 ≤ (B.start i:ℝ)
  safe : calm (B.table.make ε θ) κ η T z

def start (n : ℕ) := memory n + 2

namespace Run
variable (h : Run B ε θ κ η b T z)
include h

theorem positive : 0 < κ := h.fit.built.valid.delta.1.trans_le h.kappa
theorem precise (ht : start n ≤ t) (hu : t ≤ T) :
    Background.precise A η (X t) := h.safe.1.at_date ht hu _ _

theorem error (ht : start n + Calendar.span n ≤ t) (hu : t ≤ T) :
    |Yₜ t - (B.base Vₜ β₀ t + B.passive Yₜ t) - Z A z t| ≤ D/1000 := by
  have he := h.fit.built.delayed (v := Vₜ) (t := t) (fun _ => level _) Yₜ b.alpha
  rw [← he]
  exact (delay h.fit.legal h.fit.built.valid.bound h.safe.1
    (by unfold start at ht;rw [span_eq] at ht;omega) hu).trans h.small

theorem track : Track B Vₜ Yₜ (start n) T 1 β₀ (2*κ) := by
  have hp := h.positive
  refine ⟨h.fit.built.valid,by norm_num,h.fit.quota,by positivity,fun s _ _ => level s,
    fun _ _ _ => ⟨1,by simpa using mul_nonneg zero_le_two hp.le,rfl⟩,?_⟩
  intro t ht hu
  have he := abs_le.mp (h.error (x := x) ht hu)
  have hl := abs_le.mp (h.safe.2 t (by unfold start at ht;omega) hu)
  rw [abs_le];constructor <;> linarith [he.1,he.2,hl.1,hl.2,h.kappa]

theorem ordinary (ht : start n + Calendar.span n ≤ t) (hu : t ≤ T)
    (hz : |Z A z t| ≤ D/100) :
    Ordinary B β₀ Vₜ Yₜ t := by
  have he := abs_le.mp (h.error (x := x) ht hu)
  rw [Ordinary,abs_le];constructor <;> linarith [he.1,he.2,(abs_le.mp hz).1,(abs_le.mp hz).2,h.fit.built.valid.delta.1]

end Run

end Empirical
end Competing
