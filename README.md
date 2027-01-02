[![Lean verification](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml/badge.svg?branch=lean-principal-results-20270102)](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml)

# Competing attractors and the asymptotic optimality of Whittle's index policy

**Haibo Lu · Shanghai Institute of Technology**

[Zenodo DOI](https://doi.org/10.5281/zenodo.25864782) · [Hexagon preprint](https://hexagonmath.org/2701.00486v1) · [Read the preprint (PDF)](Whittle-Competing-Attractors.pdf) · [Complete source and reproducibility archive](artifacts/whittle-article-final.zip) · [LaTeX source](article/manuscript/whittle.tex) · [Reproduction guide](article/supplement/README.md)

## Lean 4 proofs

The [formalization](formalization/README.md) gives **31 locally checked proofs**. The [theorem index](formalization/STATEMENT-CORRESPONDENCE.tsv) links each exact proposition to its proof, standalone challenge and CI group. The badge above tracks the [official verification workflow](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml).

| Scope | Results |
|---|---|
| 8 main theorems | 1.1, 1.2, 2.1, 3.6, 4.2, 7.1, 8.1 and 8.2 |
| 9 numbered supporting results | Lemmas 2.2, 2.3, 3.3 and 3.4, Propositions 3.1 and 4.3, Corollaries 3.7, 3.8 and 6.1 |
| 4 aggregates | `positiveTheory`, `fixedArm`, `principal`, `supporting` |
| 10 further clauses | `finiteLaw`, `populationLaw`, `positiveEvaluation`, `minimaExist`, `modelChecks`, `compilation`, `queueLaw`, `rootComparison`, `slackCriterion`, `strictCertificates` |

[One common witness](formalization/Solutions/SameArm.lean) supplies a single arm for the accumulation intervals, both $\Pi^0_3$-completeness results and the intervention-frequency tradeoff. The formal gap compares Whittle’s value with the hard-budget optimum. An intervention counts one date when the active counts by state differ from Whittle’s. See the [exact scope and build instructions](formalization/README.md) for the hypotheses and limits.

## Problem and motivation

This paper studies the large-population optimality of Whittle's index policy for identical finite-state restless bandits with simultaneous transitions and a hard per-date activation quota. It compares the long-run average reward of the index policy to the best feasible causal policy, taking the time average at each finite population size before passing to the population limit. The question is how the stationary mass of competing recurrent orbits determines optimality, particularly when their exponential stationary rates tie.

## Main contributions

- **Benchmark and positive criteria (Theorem 2.1, Proposition 3.1, Theorem 3.6, Corollaries 3.7–3.8).** A uniform square-root comparison to the single-arm relaxation, a limiting occupation criterion, and computable stationary exponential rates under the stated hypotheses. Strict comparisons among tree costs give terminating certificates. At a strictly split fixed point, exponential decay of the gap to the hard-budget optimum is equivalent to the fixed point being the sole minimizing orbit.
- **A fixed-arm impossibility and classification result (Theorems 1.1–1.2 and 4.2).** For a single fixed finite, positive rational, strictly indexable arm with distinct indices, varying only a rational quota yields precisely the stated family of accumulation intervals for the optimality gap. Vanishing of the gap and convergence of Whittle's reward are each $\Pi^0_3$-complete under computable many-one reductions.
- **Recovery by changing priorities (Theorems 7.1, 8.1–8.2).** For the constructed arm, the best attainable gain is characterized at every allowable intervention frequency. The result includes the leading unavoidable binomial cost of the hard quota and the common exponent of the return time and reciprocal intervention frequency.

## Scope and limitations

The positive stationary comparison assumes the specified positivity, rationality, strict indexability, distinct indices, and finite chain recurrence conditions; Theorem 2.1 uses its own irreducibility and aperiodicity hypotheses. The equality of stationary rates is not a universal finite test. The impossibility theorem is existential for one large finite arm; it does not imply hardness for every tie or for any prescribed small arm. Every finite-size chain in that construction remains exactly computable. Recovery results apply to the constructed arm on their specified quota intervals, and intervention frequency counts dates rather than individual arm reassignments. No complete transition matrix of the large arm has been enumerated. The literature comparison is not a claim of exhaustive priority.

The article supplement exercises selected finite ingredients with exact integer and rational arithmetic. The Lean proofs are separate from these numerical examples. The article is a preprint.

## Reproduce

The complete original article package is also unpacked in [article/](article/README.md). Check the repository files and then build and reproduce from the article directory:

```sh
sha256sum -c SHA256SUMS
cd article
sha256sum -c SHA256SUMS
sh build.sh
python3 -B supplement/reproduce.py
```

Requirements: a POSIX shell, a recent full TeX Live distribution, and Python 3.10 or newer. No external data, network service, or random seed is needed. A different TeX distribution or font set may change the rebuilt PDF. The published preprint is 90 A4 pages (main text ends on page 38).

[Author's scope and checks](article/checks/self-audit.md) · [Related-work notes](article/checks/literature.md) · [Finite calculation output](article/supplement/results.json)

## Related work

This manuscript is distinct from [Sharp asymptotic losses and optimality gaps of Whittle index policies at singular equilibria](https://github.com/h-lu/whittle-index-singular-equilibrium), which studies different rate phenomena. The present paper is focused on competing attractors, the stationary-rate tie, and priority intervention.

## License

The paper, its author-created source and reproduction materials retain [CC BY 4.0](PAPER-LICENSE).
The Lean software is licensed under [Apache-2.0](LICENSE). See [license scope](LICENSE-SCOPE.md) and the [third-party notices](formalization/NOTICE).
