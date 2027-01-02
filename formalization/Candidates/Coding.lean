module
public import Candidates.Spectrum

/-! Unproved intermediate claims of §4. The program codes of Mathlib and
the paper's bit-emitting machines have different roles. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

variable {d : ℕ}

/-- Infinite output names a sequence in its actual order, with arbitrary delays. -/
def emits (e : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ j, ∀ᶠ s in atTop, (Tape.complete e s)[j]? = some (a j)

/-- The padding operation is effective and does not wait for the first term.
It suffices to use machines that ignore their input. -/
def compilation : Prop :=
  ∃ translate : Program × ℕ → ℕ, Computable translate ∧
    ∀ p m, m < translate (p,m) ∧
      ∀ a, computes p a → unitSequence a → emits (translate (p,m)) a

def queueLaw : Prop :=
  Computable (fun es : ℕ × ℕ => nameQ (Tape.h es.1 es.2)) ∧
  ∀ e : ℕ, unitSequence (Tape.h e) ∧
    (∀ s : ℕ, |Tape.h e (s+1) - Tape.h e s| ≤ 1 / ((s : ℚ)+1)) ∧
    acc (fun s => (Tape.h e s : ℝ)) = targetInterval (Tape.h e) ∧
    (0 < e → ∀ a, emits e a → targetInterval (Tape.h e) = targetInterval a)

/-- A fixed profile and inverse can both be approximated with effective moduli. -/
def profileLaw (C : Construction d) : Prop :=
  let U : Segment := ⟨0,1⟩
  StrictMonoOn C.profile U.closed ∧ Set.BijOn C.profile U.closed U.closed ∧
  ContinuousOn C.profile U.closed ∧ effectiveScalar U C.profile ∧
  effectiveScalar U (Function.invFunOn C.profile U.closed)

/-- Same reduction in both problems and for every rule. The negative branch
has a zero lower limit and a positive upper limit, not necessarily limit one. -/
def commonReduction (C : Construction d) : Prop :=
  ∀ p : ℕ → Prop, pi03 p → ∃ f : ℕ → QCode, Computable f ∧
    ∀ e, C.I.valid (f e) ∧
      ∀ B : Sizes, (B = multiples (readQ (f e)) ∨ full B) →
        along B (readQ (f e)) → ∀ ι : Starts d,
          let G := gapSeq C.D ι B
          (p e ↔ Tendsto G atTop (𝓝 0)) ∧
          (p e ↔ ∃ v : ℝ, Tendsto (rewardSeq C.D ι B) atTop (𝓝 v)) ∧
          (¬p e → liminf G atTop = 0 ∧ 0 < limsup G atTop)

end Competing.Candidate
