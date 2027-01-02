module
public import Competing.Effective
public import Competing.Single

/-! Finite rational data shared by every fixed-arm conclusion. No component is
a claimed result, a gap sequence, a policy value or a rate function. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Encodable
namespace Competing

abbrev QCov := Fin 2 → Fin 2 → ℚ

/-- Raw data only. In increasing state numbers the designated states must occur
consecutively as D₀, C₁, C₂, ℓ. The trigger centre also selects a phase by finite
mean iteration under Whittle. -/
structure Construction (d : ℕ) where
  arm : RationalArm d
  J : Segment
  I : Segment
  πQ : QVec d
  center : QVec d
  radius : ℚ
  triggerRadius : ℚ
  D₀ : State d
  C₁ : State d
  C₂ : State d
  low : State d
  L : ℕ
  land : ℕ
  covariance : QCov

variable {d : ℕ}

def swapRank (i j : State d) (k : State d) : ℕ := (Equiv.swap i j k).val

def ball (x : V d) (r : ℝ) : Set (V d) :=
  {y | simplex y ∧ tv y x ≤ r}

namespace Construction
variable (C : Construction d)
abbrev D := C.arm.real
def π := realVec C.πQ
def sigma : Mat 2 := Matrix.of fun i j => (C.covariance i j : ℝ)

/-- Rational affine rescaling J → [3/5,4/5]. -/
def ξ (q : ℝ) : ℝ :=
  3/5 + (q - C.J.left) / (5 * ((C.J.right : ℝ) - C.J.left))

def quotaAt (x : ℝ) : ℝ :=
  C.J.left + 5 * (x - 3/5) * ((C.J.right : ℝ) - C.J.left)

def Vstar : ℝ := C.D.relaxed C.J.left
def cycleCost : ℝ := 1 + 1/(C.L : ℝ)

def A₀ : Set (V d) := ball C.π C.radius
def trigger : Set (V d) := ball (realVec C.center) C.triggerRadius

/-- §C.2 and Lemma 7.3 place this fixed rational centre inside a common basin
with exact finite landing. Choose land periods after the transient. -/
def phase (q : ℝ) : V d :=
  (C.D.fluid q)^[C.land*C.L] (realVec C.center)

def H (q : ℝ) : Orbit d := C.D.sites q (C.phase q) C.L
def A₁ (q : ℝ) : Set (V d) :=
  {x | ∃ y ∈ C.H q, x ∈ ball y C.radius}

def permanentRank := swapRank C.C₂ C.low
def pulseRank := swapRank C.D₀ C.C₁

def permanent (b : Budget) (ι : Initial d b) : ℝ := C.D.orderValue C.permanentRank b ι

/-- Static record that can be printed as a natural number. -/
def code : ℕ :=
  encode (C.arm.code, C.J.code, C.I.code, vecCode C.πQ, vecCode C.center,
    nameQ C.radius, nameQ C.triggerRadius, C.D₀.val, C.C₁.val, C.C₂.val,
    C.low.val, C.L, C.land, List.ofFn fun i => vecCode (C.covariance i))

def adjacent : Prop :=
  C.C₁.val = C.D₀.val + 1 ∧ C.C₂.val = C.C₁.val + 1 ∧ C.low.val = C.C₂.val + 1

/-- The capacities and prices in §8 come from this same model. -/
def a : ℝ := ∑ i ∈ Finset.Iic C.D₀, C.π i
def cheapest : ℝ := C.D.slack 0 C.C₁ true

def capRate (q : ℝ) : ℝ :=
  q * Real.log (q/C.a) + (1-q) * Real.log ((1-q)/(1-C.a))

def B₀ (q : ℝ) : ℝ := C.D.between q {C.π} (C.H q)
def B₁ (q : ℝ) : ℝ := C.D.between q (C.H q) {C.π}

end Construction
end Competing
