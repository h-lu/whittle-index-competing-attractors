module
public import Competing.Core
public import Mathlib.Computability.Reduce
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rational data, effective names and the population-size conventions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing

abbrev QCode := ℤ × ℕ
def nameQ (q : ℚ) : QCode := (q.num, q.den - 1)
def readQ (s : QCode) : ℚ := (s.1 : ℚ) / ((s.2 : ℚ) + 1)
abbrev Program := Nat.Partrec.Code

/-- The result is the actual output of a single partial recursive program. -/
def Prints {α β : Type} [Primcodable α] [Primcodable β] (c : Program) (x : α) (y : β) : Prop :=
  encode y ∈ c.eval (encode x)

def Halts {α : Type} [Primcodable α] (c : Program) (x : α) : Prop :=
  (c.eval (encode x)).Dom

structure Segment where
  left : ℚ
  right : ℚ

def Segment.closed (I : Segment) : Set ℝ := Set.Icc (I.left : ℝ) I.right
def Segment.inside (I : Segment) : Set ℝ := Set.Ioo (I.left : ℝ) I.right
def Segment.nontrivial (I : Segment) : Prop := 0 < I.left ∧ I.left < I.right ∧ I.right < 1
def Segment.code (I : Segment) : QCode × QCode := (nameQ I.left, nameQ I.right)
def Segment.valid (I : Segment) (s : QCode) : Prop :=
  nameQ (readQ s) = s ∧ (readQ s : ℝ) ∈ I.closed

variable {d : ℕ}
abbrev QVec (d : ℕ) := State d → ℚ
abbrev VecCode := List QCode
def realVec (x : QVec d) : V d := vec fun i => (x i : ℝ)
def vecCode (x : QVec d) : VecCode := List.ofFn fun i => nameQ (x i)
def tv (x y : V d) : ℝ := (∑ i, |x i - y i|) / 2

/-- The exact input consists only of two transition arrays and two reward vectors. -/
structure RationalArm (d : ℕ) where
  transition : Bool → State d → State d → ℚ
  reward : Bool → State d → ℚ

def RationalArm.real (A : RationalArm d) : Arm d where
  P a i j := A.transition a i j
  r a i := A.reward a i

def RationalArm.code (A : RationalArm d) : ℕ :=
  encode (d, [false, true].map fun a =>
    (List.ofFn fun i => vecCode (A.transition a i), vecCode (A.reward a)))

/-- In particular the passive set is a closed upper ray with least member index i.
The two equivalences exclude any other ties. -/
def Arm.strict (D : Arm d) : Prop :=
  ∀ (ν : ℝ) (i : State d), (D.optimalAction ν i false ↔ D.index i ≤ ν) ∧
    (D.optimalAction ν i true ↔ ν ≤ D.index i)

def RationalArm.good (A : RationalArm d) : Prop :=
  A.real.Stochastic ∧ (∀ a i j, 0 < A.transition a i j) ∧
  A.real.strict ∧ StrictAnti A.real.index

def Arm.bounded (D : Arm d) : Prop :=
  ∃ M : ℝ, ∀ a i, |D.r a i| ≤ M

abbrev Occupation (d : ℕ) := State d → Bool → ℝ
def z (q : ℝ) (x : V d) : Occupation d := fun i a =>
  if a then Arm.allocation q x i else x i - Arm.allocation q x i

def splitAt (q : ℝ) (x : V d) (i : State d) : Prop :=
  0 < z q x i false ∧ 0 < z q x i true

def Arm.supporting (D : Arm d) (q ν : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, D.relaxed u ≤ D.relaxed q + ν * (u - q)

abbrev Starts (d : ℕ) := (b : Budget) → Initial d b
abbrev Sizes := ℕ → Budget

/-- All sufficiently large sizes, with no omissions. -/
def full (B : Sizes) : Prop := ∀ᶠ n in atTop, (B n).N = n
def along (B : Sizes) (q : ℝ) : Prop :=
  Tendsto (fun n => (B n).N) atTop atTop ∧
  Tendsto (fun n => (B n).alpha) atTop (𝓝 q)

/-- Padding for arguments outside the eventual admissible set only. -/
def budget (N K : ℕ) : Budget :=
  if h : 0 < K ∧ K < N then ⟨N, K, h.1, h.2⟩ else ⟨2, 1, by decide, by decide⟩

def multiples (q : ℚ) : Sizes := fun n =>
  budget ((n+1)*q.den) ((n+1)*q.num.toNat)

def gapSeq (D : Arm d) (ι : Starts d) (B : Sizes) : ℕ → ℝ :=
  fun n => D.gap (B n) (ι (B n))

def rewardSeq (D : Arm d) (ι : Starts d) (B : Sizes) : ℕ → ℝ :=
  fun n => D.wValue (B n) (ι (B n))

def uniformLarge (S : Set ℝ) (p : Budget → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ b : Budget, N₀ ≤ b.N → b.alpha ∈ S → p b

def expSmall (B : Sizes) (x : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, x n ≤ Real.exp (-c * (B n).N)

/-- Uniform relative error is expressed by inequalities, including at zero. -/
def relative (ε actual target : ℝ) : Prop := |actual - target| ≤ ε * target

end Competing
