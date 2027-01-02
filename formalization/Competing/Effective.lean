module
public import Competing.Cost

/-! Observable data returned by the algorithms in §§3–4. Only rational arrays
and natural numbers are passed to programs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Encodable
namespace Competing

variable {d : ℕ}

/-- Rational sites with no omissions and no extraneous points. -/
def siteAnswer (D : Arm d) (q : ℝ) (xs : List (QVec d)) : Prop :=
  xs.Nodup ∧ ∀ x, D.chain q x ↔ ∃ y ∈ xs, x = realVec y

/-- A record for one site, including least period, active and passive masses and
the one-date per-arm reward. Listing all records also determines the cycle means. -/
abbrev SiteRecord (d : ℕ) := QVec d × ℕ × QVec d × QVec d × ℚ
def recordCode (r : SiteRecord d) : VecCode × ℕ × VecCode × VecCode × QCode :=
  (vecCode r.1, r.2.1, vecCode r.2.2.1, vecCode r.2.2.2.1, nameQ r.2.2.2.2)

def exactList (D : Arm d) (I : Segment) (c : Program) : Prop :=
  ∀ q : ℚ, (q : ℝ) ∈ I.closed → ∃ rs : List (SiteRecord d),
    Prints c (nameQ q) (rs.map recordCode) ∧ siteAnswer D q (rs.map Prod.fst) ∧
    ∀ r ∈ rs, let x := realVec r.1
      D.period q x r.2.1 ∧
      (∀ i, z q x i true = r.2.2.1 i ∧ z q x i false = r.2.2.2.1 i) ∧
      D.priorityReward q x = r.2.2.2.2

/-- Oracle-free rational evaluation and an effective uniform modulus on
R × Δ. The two program arguments can be shared across input instances. -/
def effectiveField (input : ℕ) (R : Set ℝ) (f : ℝ → V d → ℝ)
    (approx modulus : Program) : Prop :=
  (∀ (q : ℚ) (x : QVec d) (ε : ℚ), (q : ℝ) ∈ R → simplex (realVec x) → 0 < ε →
    ∃ v : ℚ, Prints approx (input, nameQ q, vecCode x, nameQ ε) (nameQ v) ∧
      |(v : ℝ) - f q (realVec x)| ≤ ε) ∧
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (input, nameQ ε) (nameQ δ) ∧
    ∀ q ∈ R, ∀ q' ∈ R, ∀ x y, simplex x → simplex y →
      |q-q'| + tv x y < δ → |f q x - f q' y| ≤ ε

def effectiveScalar (I : Segment) (f : ℝ → ℝ) : Prop :=
  ∃ approx modulus : Program,
    (∀ q ε : ℚ, (q : ℝ) ∈ I.closed → 0 < ε →
      ∃ v : ℚ, Prints approx (nameQ q, nameQ ε) (nameQ v) ∧ |(v : ℝ) - f q| ≤ ε) ∧
    ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ Prints modulus (nameQ ε) (nameQ δ) ∧
      ∀ q ∈ I.closed, ∀ q' ∈ I.closed, |q-q'| < δ → |f q - f q'| ≤ ε

/-- Input to both approximation and precision algorithms. Point inputs contain
no upper bound on the period or cardinality of the recurrent set. -/
def rateInput (A : RationalArm d) (R : Domain d) : ℕ := Nat.pair A.code R.code

def gridError (D : Arm d) (q : ℝ) (b : Budget) (ι : Initial d b) (m : Counts d) : ℝ :=
  |-(Real.log (D.atom b ι m)) / b.N - D.rate q (proportions b m)|

def rateGuarantee (D : Arm d) (S : Set ℝ) (ε : ℚ) (N₀ : ℕ) (δ : ℚ) : Prop :=
  0 < δ ∧ ∀ q ∈ S, ∀ b : Budget, N₀ ≤ b.N → |b.alpha - q| < δ →
    ∀ (ι : Initial d b) (m : Counts d), ValidCounts b m →
      0 < D.atom b ι m ∧ gridError D q b ι m ≤ ε

def rateCertificate (input : ℕ) (D : Arm d) (S : Set ℝ) (bound : Program) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ (N₀ : ℕ) (δ : ℚ),
    Prints bound (input, nameQ ε) (N₀, nameQ δ) ∧ rateGuarantee D S ε N₀ δ

end Competing
