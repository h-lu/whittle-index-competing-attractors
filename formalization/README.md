[![Lean verification](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml/badge.svg?branch=lean-principal-results-20270102)](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml)

# Lean proofs for Whittle’s index policy with competing attractors

This project formalizes the principal results of Haibo Lu’s [90-page paper](../Whittle-Competing-Attractors.pdf) at [revision 220002b0](https://github.com/h-lu/whittle-index-competing-attractors/tree/220002b0a758e865cb82f1a7be7ec1f5f75bb36f), [Zenodo 25864782](https://doi.org/10.5281/zenodo.25864782) and [Hexagon 2701.00486v1](https://hexagonmath.org/2701.00486v1).

The [theorem index](STATEMENT-CORRESPONDENCE.tsv) lists 31 exact closed proofs. Each `Competing.Solution.proves_x` has type `Competing.Candidate.x`. The [model](Competing) and [statements](Candidates) retain their original names and quantifiers. [Solutions.Checked](Solutions/Checked.lean) brings all 31 results into one environment. The [aggregate statements](Candidates.lean) separate the principal and supporting obligations.

| Group | Count | Scope | Proofs | Standalone challenge | Config |
|---|---:|---|---|---|---|
| Positive | 13 | Theorems 2.1 and 3.6, Lemmas 2.2, 2.3, 3.3 and 3.4, Proposition 3.1, Corollaries 3.7 and 3.8, `positiveTheory`, `rootComparison`, `slackCriterion` and `strictCertificates` | [Positive](Solutions/Positive.lean) | [Positive](Validation/Positive.lean) | [JSON](Config/Positive.json) |
| Foundations | 8 | `finiteLaw`, `populationLaw`, `positiveEvaluation`, `minimaExist`, `modelChecks`, `compilation`, `queueLaw` and `supporting` | [Foundations](Solutions/Foundations.lean) | [Foundations](Validation/Foundations.lean) | [JSON](Config/Foundations.json) |
| Transfer | 2 | Theorem 4.2 and Proposition 4.3 | [Transfer](Solutions/Transfer.lean) | [Transfer](Validation/Transfer.lean) | [JSON](Config/Transfer.json) |
| Spectrum | 3 | Theorems 1.1 and 1.2 and Corollary 6.1 | [Spectrum](Solutions/Spectrum.lean) | [Spectrum](Validation/Spectrum.lean) | [JSON](Config/Spectrum.json) |
| Recovery | 3 | Theorems 7.1, 8.1 and 8.2 | [Recovery](Solutions/Recovery.lean) | [Recovery](Validation/Recovery.lean) | [JSON](Config/Recovery.json) |
| SameArm | 1 | `fixedArm` | [SameArm](Solutions/SameArm.lean) | [SameArm](Validation/SameArm.lean) | [JSON](Config/SameArm.json) |
| Joint | 1 | `principal` | [Joint](Solutions/Joint.lean) | [Joint](Validation/Joint.lean) | [JSON](Config/Joint.json) |

## Reading the claims

The [controlled process](Competing/Core.lean) uses labelled populations and randomized policies on the observed history. Exactly $K$ arms are active at each date. The true gap is `Arm.hard - Arm.wValue`. The proof accounts separately for the loss of the hard optimum to the relaxation. [An intervention](Competing/Control.lean) counts one date when the vector of active counts by state differs from Whittle’s. Permuting labels within a state leaves this count unchanged.

[The fixed-arm proof](Solutions/SameArm.lean) uses a [terminating discovery procedure](Solutions/Fixed/Issue.lean) once. A single finite positive rational arm with distinct Whittle indices and strict indexability satisfies [all eleven clauses](Candidates/Joint.lean). Varying only the rational quota realizes exactly the closed intervals between the lower and upper limits of computable rational sequences in $[0,1]$, including singletons. A [common computable reduction](Candidates/Coding.lean) establishes hardness for both convergence of the gap to zero and convergence of Whittle’s reward. The proofs also establish membership in $\Pi^0_3$ for both problems. The intervention frontier holds uniformly for the budgets, starts and frequency bounds in [the statement](Candidates/Recovery.lean).

Three supporting results have narrower scope in the formalization.

- **Proposition 5.3** supplies properties of the chosen arm on the constructed interval. The formal claims omit arbitrary prescribed index vectors and the identity with the specific one-step reference matrix.
- **Proposition C.3** contributes the permanent-policy comparison on the two constructed intervals. The claims omit global finite-time landing for the modified priority and the comparison on the full parameter range of (5.2).
- **Lemma 7.2** contributes bias estimates using the actual worst mean hitting time. The two asymptotic equivalents to the isolated-window expression in (7.6) are outside scope.

## Build and verification

From this directory, run `sha256sum -c SHA256SUMS` to check the sources before building. Use the [pinned Lean release](lean-toolchain) and [locked packages](lake-manifest.json). The following commands retrieve the Mathlib cache and build just the proofs.

```sh
lake exe cache get
lake build Solutions.Checked
```

To inspect the aggregate results in Lean, use

```lean
import Solutions.Checked

#check Competing.Solution.proves_principal
#check Competing.Solution.proves_supporting
#print axioms Competing.Solution.proves_fixedArm
```

Use `Solutions.Positive` separately from `Solutions.Checked` and `Solutions.Joint`. The standalone Positive challenge defines `Arm.byTime` first. The joint challenge defines `Arm.waitTo` first, so Lean reuses its pattern matcher for `Arm.byTime`. The two import paths keep the same equations and proof texts for Lemma 3.4 and `positiveTheory`. Each proves `Arm.byTime_eq_hitRec` by unfolding both recursions and applying reflexivity. To build both paths, run `lake build Solutions.Positive Solutions.Checked`.

A full `lake build` also builds the seven independent challenges in [Validation](Validation). They import only Mathlib and contain 31 explicitly marked comparison placeholders. Those warnings are expected. Every proof is supplied separately in [Solutions](Solutions), which imports no challenge. Load challenge and solution modules in separate environments because they deliberately give the same declarations the same names.

[Challenges](Challenges) preserves the six earlier, proof-free review files. Their historical comments, including references to the statement generator, describe the review stage. Each is the exact prefix of the matching canonical challenge. The joint challenge combines the original declaration bodies in dependency order. [The declaration index](audit/DECLARATIONS.tsv) records the modular source lines and body hashes.

The [workflow](../.github/workflows/lean.yml) uses one [metadata file](metadata) per group. The verified proof sources use only `propext`, `Classical.choice` and `Quot.sound`. The workflow provides the protected verification status for the revision it checks. For sources and licensing see [NOTICE](NOTICE), [the core origins](audit/CORE-ORIGINS.tsv) and [the proof reuse table](reports/reuse.tsv).
