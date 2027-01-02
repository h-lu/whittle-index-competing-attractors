module
public import Competing.Construction

/-! Quantifiers in §§1.2–1.3 and 4. Computability uses Mathlib's partial
recursive functions. A quota is an exact, canonical, signed rational code. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing

def acc (u : ℕ → ℝ) : Set ℝ :=
  {x | ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 x)}

def unitSequence (a : ℕ → ℚ) : Prop := ∀ n, a n ∈ Set.Icc (0 : ℚ) 1
def computes (c : Program) (a : ℕ → ℚ) : Prop := ∀ n, Prints c n (nameQ (a n))

def targetInterval (a : ℕ → ℚ) : Set ℝ :=
  let u := fun n => (a n : ℝ)
  Set.Icc (liminf u atTop) (limsup u atTop)

/-- A solution is a total computable map, defined once for all programs. Its
specification applies when the input computes a sequence in the unit interval. -/
abbrev IntervalCompiler := Program → QCode × QCode
abbrev RuleCode := QCode × ℕ → ℕ
abbrev Schedule := ℚ → Sizes

def byRule (K : RuleCode) : Schedule := fun q n => budget n (K (nameQ q, n))
def admissible (I : Segment) (K : RuleCode) : Prop :=
  Computable K ∧ ∀ q : ℚ, (q : ℝ) ∈ I.closed →
    full (byRule K q) ∧ along (byRule K q) q

/-- i,j,k range over all nonnegative integers. The matrix is computably
decidable, not an arbitrary Lean instance of excluded middle. -/
def pi03 {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ D : α × ℕ × ℕ × ℕ → Prop, ComputablePred D ∧
    ∀ x, p x ↔ ∀ i, ∃ j, ∀ k, D (x,i,j,k)

/-- The range condition also applies to no-instances. This spells out
ManyOneReducible with the additional requirement of valid outputs. -/
def hardOn {α : Type} [Primcodable α] (valid yes : α → Prop) : Prop :=
  ∀ p : ℕ → Prop, pi03 p →
    ∃ f : ℕ → α, Computable f ∧ ∀ e, valid (f e) ∧ (p e ↔ yes (f e))

def completeOn (I : Segment) (yes : QCode → Prop) : Prop :=
  pi03 (fun x => I.valid x ∧ yes x) ∧ hardOn I.valid yes

/-- On a promise, the upper test is required to agree only on legal inputs.
In particular it need not decide correctness of an arbitrary supplied algorithm. -/
def promisedComplete {α : Type} [Primcodable α] (valid yes : α → Prop) : Prop :=
  (∃ p : α → Prop, pi03 p ∧ ∀ x, valid x → (p x ↔ yes x)) ∧ hardOn valid yes

def noRecognizer {α : Type} [Primcodable α] (valid zero one : α → Prop) : Prop :=
  (¬ ∃ r : α → Prop, REPred r ∧ ∀ x, valid x → (zero x ∨ one x) → (r x ↔ zero x)) ∧
  (¬ ∃ r : α → Prop, REPred r ∧ ∀ x, valid x → (zero x ∨ one x) → (r x ↔ one x))

variable {d : ℕ}
namespace Construction
variable (C : Construction d)

def spectrumAt (ι : Starts d) (q : ℚ) : Set ℝ := acc (gapSeq C.D ι (multiples q))

def tendsGap (ι : Starts d) (B : Schedule) (v : ℝ) (x : QCode) : Prop :=
  Tendsto (gapSeq C.D ι (B (readQ x))) atTop (𝓝 v)

def convergesW (ι : Starts d) (B : Schedule) (x : QCode) : Prop :=
  ∃ v : ℝ, Tendsto (rewardSeq C.D ι (B (readQ x))) atTop (𝓝 v)

/-- Supplied information in Corollary 6.1. The program interfaces are those
of Theorem 3.6 with a singleton quota. -/
abbrev Advice := List VecCode × Program × Program × Program
abbrev Supplemented := QCode × Advice

def certified (z : Supplemented) : Prop :=
  let q := readQ z.1
  let input := rateInput C.arm (.point q)
  C.I.valid z.1 ∧
  (∃ xs : List (QVec d), xs.map vecCode = z.2.1 ∧ siteAnswer C.D q xs) ∧
  effectiveField input {(q : ℝ)} C.D.rate z.2.2.1 z.2.2.2.1 ∧
  rateCertificate input C.D {(q : ℝ)} z.2.2.2.2

end Construction
end Competing
