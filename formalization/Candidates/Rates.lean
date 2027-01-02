module
public import Competing.Effective

/-! Unproved positive criteria from §3. The theorem at a tie is about the
hard optimum. No computability assumption is made on a converging size path. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Competing.Candidate

/-- Proposition 3.1. On promised rational data, halt exactly for finite chain
recurrence and return the full list. No supplied list in this search. -/
def proposition3_1 : Prop :=
  (∀ (d : ℕ) (A : RationalArm d), A.good → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
    A.real.finiteChain q → A.real.phaseConclusion q) ∧
  ∃ c : Program, ∀ (d : ℕ) (A : RationalArm d), A.good → ∀ q : ℚ, 0 < q → q < 1 →
    let x := (A.code, nameQ q)
    (Halts c x ↔ A.real.finiteChain q) ∧
    (Halts c x → ∃ xs : List (QVec d),
      Prints c x (xs.map vecCode) ∧ siteAnswer A.real q xs)

/-- Theorem 3.6, (3.8)–(3.9). One triple of ordinary programs handles both
rational points and all supplied-list bands, jointly in quota and grid point.
The N₀,δ guarantee does not require the implemented quota to stay inside R. -/
def theorem3_6 : Prop :=
  ∃ approx modulus bound : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∀ R : Domain d, R.valid A.real →
      let D := A.real
      let input := rateInput A R
      ContinuousOn (fun p : ℝ × V d => D.rate p.1 p.2) (R.set ×ˢ {x | simplex x}) ∧
      effectiveField input R.set D.rate approx modulus ∧
      rateCertificate input D R.set bound ∧
      ∀ q ∈ R.set,
        (∀ E, D.orbit q E → ∀ x ∈ E, D.rate q x = D.u q E) ∧
        (∀ y, simplex y → (D.rate q y = 0 ↔ ∃ E, D.minimizing q E ∧ y ∈ E)) ∧
        ∀ B, along B q → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          ∀ ι m, ValidCounts (B n) m → gridError D q (B n) ι m ≤ ε

/-- Tests in the two strict directions. No decision of equality is required.
The finiteness search can run first, so divergence outside it is intentional. -/
def strictCertificates : Prop :=
  ∃ less more : Program, ∀ (d : ℕ) (A : RationalArm d), A.good →
    ∀ q : ℚ, 0 < q → q < 1 → ∀ p, A.real.Fixed q p →
      (Halts less (A.code, nameQ q) ↔ A.real.finiteChain q ∧ A.real.sole q p) ∧
      (Halts more (A.code, nameQ q) ↔ A.real.finiteChain q ∧ A.real.beaten q p)

/-- Corollary 3.7. The inequalities concern the actual gap at arbitrary
implemented quotas, with an explicit meaning for the no-competitor case. -/
def corollary3_7 : Prop :=
  strictCertificates ∧
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∀ q, inDomain D q → ∀ p, D.Fixed q p → ∀ B, along B q →
    ∀ ι : (n : ℕ) → Initial d (B n),
      let G := fun n => D.gap (B n) (ι n)
      let losses := D.minLosses q
      IsLeast losses (sInf losses) ∧ IsGreatest losses (sSup losses) ∧
      sInf losses ≤ liminf G atTop ∧ liminf G atTop ≤ limsup G atTop ∧
      limsup G atTop ≤ sSup losses ∧
      (D.sole q p → Tendsto G atTop (𝓝 0)) ∧
      (D.beaten q p → 0 < liminf G atTop)

/-- Corollary 3.8. Exponential accuracy iff a unique minimizing root at the
strict split. The hard-budget loss and gap have different scales at a tie. -/
def corollary3_8 : Prop :=
  ∀ (d : ℕ) (A : RationalArm d), A.good →
    let D := A.real
    ∀ q, inDomain D q → ∀ p, D.Fixed q p → (∃ i, splitAt q p i) →
    ∀ B, along B q → ∀ ι : (n : ℕ) → Initial d (B n),
      let G := fun n => D.gap (B n) (ι n)
      (expSmall B G ↔ D.sole q p) ∧
      (D.tied q p →
        expSmall B (fun n => D.lossOpt (B n) (ι n)) ∧
        (∀ᶠ n in atTop, 0 < G n) ∧
        Tendsto (fun n => -Real.log (G n) / (B n).N) atTop (𝓝 0))

end Competing.Candidate
