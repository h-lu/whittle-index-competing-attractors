module
public import Competing.Decision
public import Candidates.Transfer

/-! Unproved Theorems 1.1 and 1.2 and Corollary 6.1. The closed targets at
the bottom demand simultaneous witnesses, including the interval compiler. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open Competing.Construction
namespace Competing.Candidate

variable {d : ℕ}

/-- The opening of Theorem 1.1 on its own. The fixed point and second
orbit are bound *inside* the real quota quantifier. -/
def rangeMinima (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, C.D.finiteChain q ∧ ∃ p E,
    (∀ x, C.D.Fixed q x ↔ x = p) ∧ (∃! i, splitAt q p i) ∧
    C.D.orbit q {p} ∧ C.D.attracting q E ∧ E ≠ {p} ∧ 0 < C.D.orbitLoss q E ∧
    ∀ F, C.D.minimizing q F ↔ F = {p} ∨ F = E

/-- Corollary 6.1 identifies the two orbits of this particular construction. -/
def twoMinima (C : Construction d) : Prop :=
  ∀ q ∈ C.I.closed, C.D.finiteChain q ∧
    (∀ p, C.D.Fixed q p ↔ p = C.π) ∧ (∃! i, splitAt q C.π i) ∧
    C.D.orbit q {C.π} ∧ C.D.attracting q (C.H q) ∧ C.H q ≠ {C.π} ∧
    0 < C.D.orbitLoss q (C.H q) ∧
    ∀ E, C.D.minimizing q E ↔ E = {C.π} ∨ E = C.H q

def intervalAtEach (C : Construction d) : Prop :=
  ∀ ι : Starts d, ∀ q : ℚ, (q : ℝ) ∈ C.I.closed →
    (∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ C.spectrumAt ι q = Set.Icc a b) ∧
    ∀ B, full B → along B q → acc (gapSeq C.D ι B) = C.spectrumAt ι q

/-- Actual equality of families, including singleton intervals. -/
def exactlyIntervals (C : Construction d) : Prop :=
  ∀ ι : Starts d, ∀ S : Set ℝ,
    (∃ q : ℚ, (q : ℝ) ∈ C.I.closed ∧ C.spectrumAt ι q = S) ↔
    (∃ a : ℕ → ℚ, unitSequence a ∧ Computable (nameQ ∘ a) ∧ targetInterval a = S)

/-- No convergence assumption on the quota fractions inside the output interval. -/
def effectiveIntervals (C : Construction d) : Prop :=
  ∃ make : IntervalCompiler, Computable make ∧
    ∀ (p : Program) (a : ℕ → ℚ), computes p a → unitSequence a →
      ∃ I : Segment, I.nontrivial ∧ I.closed ⊆ C.I.closed ∧ make p = I.code ∧
        ∀ B : Sizes, full B → (∀ᶠ n in atTop, (B n).alpha ∈ I.closed) →
          ∀ ι : Starts d, acc (gapSeq C.D ι B) = targetInterval a
attribute [local instance] Competing.tv._proof_1 in
/-- The same positive c as in the permanent comparison controls the ratio.
Both its denominator and the upper bound on the gap are essential. -/
def permanentRecovery (C : Construction d) : Prop :=
  let V₀ := C.D.relaxed C.I.left
  (∀ q ∈ C.I.closed, C.D.relaxed q = V₀) ∧ logBounds C C.I.closed ∧
  ∃ c : ℝ, permanentComparison C C.I.closed V₀ c ∧
    uniformLarge C.I.closed fun b => ∀ ι,
      let missed := 1 - (C.permanent b ι - C.D.wValue b ι) / C.D.gap b ι
      0 < C.D.gap b ι ∧ 0 ≤ missed ∧ missed ≤ Real.exp (-c*b.N/2)

def spectrum (C : Construction d) : Prop :=
  C.arm.good ∧ C.D.bounded ∧ C.I.nontrivial ∧ rangeMinima C ∧ intervalAtEach C ∧
  exactlyIntervals C ∧ effectiveIntervals C ∧ permanentRecovery C

def bothProblems (C : Construction d) (ι : Starts d) (B : Schedule) : Prop :=
  completeOn C.I (C.tendsGap ι B 0) ∧ completeOn C.I (C.convergesW ι B)

def decisions (C : Construction d) : Prop :=
  ∀ ι : Starts d,
    bothProblems C ι multiples ∧
    (∀ K : RuleCode, admissible C.I K → bothProblems C ι (byRule K)) ∧
    noRecognizer C.I.valid (C.tendsGap ι multiples 0) (C.tendsGap ι multiples 1)

def bothSupplemented (C : Construction d) (ι : Starts d) (B : Schedule) : Prop :=
  promisedComplete C.certified (fun z => C.tendsGap ι B 0 z.1) ∧
  promisedComplete C.certified (fun z => C.convergesW ι B z.1)

def supplemented (C : Construction d) : Prop :=
  (∃ give : QCode → Advice, Computable give ∧ ∀ x, C.I.valid x → C.certified (x, give x)) ∧
  ∀ ι : Starts d,
    bothSupplemented C ι multiples ∧
    (∀ K, admissible C.I K → bothSupplemented C ι (byRule K)) ∧
    noRecognizer C.certified (fun z => C.tendsGap ι multiples 0 z.1)
      (fun z => C.tendsGap ι multiples 1 z.1)

def theorem1_1 : Prop := ∃ d, ∃ C : Construction d, spectrum C
def theorem1_2 : Prop := ∃ d, ∃ C : Construction d, spectrum C ∧ decisions C
def corollary6_1 : Prop :=
  ∃ d, ∃ C : Construction d, spectrum C ∧ decisions C ∧ twoMinima C ∧ supplemented C

end Competing.Candidate
