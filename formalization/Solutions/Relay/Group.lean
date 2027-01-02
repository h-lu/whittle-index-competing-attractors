module
public import Solutions.Relay.Step

/-! Copy-group operations for noisy rows. The exclusion correction is bounded using a minimum of 101 physical copies at every nonfire gate. -/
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

local notation "M" => Circuit.avg C
local notation "readings" => Calendar.read ∘ z
variable {x : ℝ}

def Group (U : Logic.Table I) (p : Fin U.circuit.n → ℝ) (g : Gate I) (x : ℝ) :=
  ∀ i, U.circuit.group i = g → p i = x

theorem Group.avg (h : Group U p g x) : (M) p g = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (Circuit.avg_bound (e := 0)
    (fun i hi => by rw [h i hi,sub_self,abs_zero])))

theorem Group.fed (h : Group U p g x) (hg : g ≠ fire) (i) : U.inputRow p i g = x :=
  Logic.Table.fed i hg h

theorem Group.zero (h : Group U p g 0) (i) : U.inputRow p i g = 0 :=
  Logic.Table.fed_zero i h

theorem feq (p : F) (hi : (C).group i ≠ g) : U.inputRow p i g = (M) p g :=
  (C).feed_ne p hi

theorem band (hp : U.Legal p) (hg : g ≠ fire) (i) :
    |U.inputRow p i g - (M) p g| ≤ 1/100 := by
  by_cases hi : (C).group i = g
  · subst g
    apply Circuit.Valid.robust (show (C).group i ≠ (C).fire from hg)
    rw [abs_le]
    have hw := Logic.Table.mean_unit hp ((C).group i)
    exact ⟨by linarith [(hp i).2,hw.1],by linarith [(hp i).1,hw.2]⟩
  rw [feq p hi,sub_self,abs_zero];norm_num

theorem mean_lower (hh : ∀ i, (C).group i = g → x ≤ p i) : x ≤ (M) p g := by
  have hp : 0 < ((C).number g:ℝ) := by exact_mod_cast (C).positive _
  have hs := sum_le_sum (s := (C).pool g) fun j hj => hh j ((C).mem_pool.mp hj)
  rw [sum_const,nsmul_eq_mul,Circuit.pool_size] at hs
  exact (le_div_iff₀' hp).mpr hs

theorem mean_upper (hh : ∀ i, (C).group i = g → p i ≤ x) : (M) p g ≤ x := by
  have hp : 0 < ((C).number g:ℝ) := by exact_mod_cast (C).positive _
  have hs := sum_le_sum (s := (C).pool g) fun j hj => hh j ((C).mem_pool.mp hj)
  rw [sum_const,nsmul_eq_mul,Circuit.pool_size] at hs
  exact (div_le_iff₀' hp).mpr hs

namespace step
variable (h : step U p q z η)
include h

theorem eqn (hi : (C).group i = g) (hg : internal g) :
    |z i - U.eqn (U.inputRow p i) (U.inputRow q i) 0 g| ≤ η := by
  rw [← hi,← Logic.Table.net_eq]
  exact h i (hi.symm ▸ hg)

theorem force (hg : internal g)
    (he : ∀ i, (C).group i = g → 1 + η ≤ U.eqn (U.inputRow p i) (U.inputRow q i) 0 g) :
    Group U readings g 1 := by
  intro i hi;apply read_one
  linarith [(abs_le.mp (h.eqn hi hg)).1,he i hi]

theorem off (hg : internal g)
    (he : ∀ i, (C).group i = g → U.eqn (U.inputRow p i) (U.inputRow q i) 0 g ≤ -η) :
    Group U readings g 0 := by
  intro i hi;apply read_zero
  linarith [(abs_le.mp (h.eqn hi hg)).2,he i hi]

end step

end Relay
end Calendar
end Competing
