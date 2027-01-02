[![Lean CI](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/whittle-index-competing-attractors/actions/workflows/lean.yml?query=branch%3Amain)

# Competing attractors and the asymptotic optimality of Whittle's index policy

**Haibo Lu · Shanghai Institute of Technology**

[Paper (90 pages)](Whittle-Competing-Attractors.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25864782) · [Hexagon](https://hexagonmath.org/2701.00486v1) · [Source and reproduction archive](artifacts/whittle-article-final.zip) · [Lean proofs](formalization/)

## Research background

[Whittle's index policy (1988)](https://doi.org/10.2307/3214163) replaces the control of a large population of restless bandits with a priority ranking of single-arm states. It is computationally attractive, but its long-run efficiency can depend on the global dynamics of the population. Existing asymptotic optimality theory, including the [exponential-convergence work of Gast, Gaujal and Yan](https://arxiv.org/abs/2012.09064v1), motivates the question beyond a single attracting equilibrium.

## Research question

Consider $N$ identical finite-state arms, simultaneous transitions, and a hard quota of exactly $K$ activations at each date. Let $G_{N,K}$ be the per-arm long-run average reward gap between the best feasible causal policy and Whittle's policy. For rational $q=K/N$, can we determine if $G_{N,Nq}\to0$ as the population grows? What happens when competing attractors have equal exponential stationary rates? If the index policy is suboptimal, how rarely must its priorities be changed to recover the loss?

The time average is taken at each finite population size before the population limit.

## Main results

1. **Positive theory (Theorems 2.1, 3.6 and Corollaries 3.7–3.8).** A uniform square-root bound compares the hard-budget optimum with the single-arm relaxation. Under the stated positivity and recurrence hypotheses, stationary exponential rates are effectively computable; strict tree-cost comparisons give terminating certificates. At a strictly split fixed point, exponential accuracy is equivalent to that point being the sole minimizing orbit.
2. **Sharp impossibility and classification (Theorems 1.1–1.2, 4.2).** A single fixed positive rational, strictly indexable arm with distinct indices realizes the prescribed family of gap accumulation intervals by varying only the rational quota. Both asymptotic optimality and convergence of Whittle's reward are $\Pi^0_3$-complete under computable many-one reductions, even with this fixed-arm restriction.
3. **Recovery frontier (Theorems 7.1, 8.1–8.2).** For the same constructed arm, the attainable reward gain is characterized at each allowed intervention frequency. Adjacent-priority changes on an exponentially small fraction of dates recover the asymptotic gap and attain the leading hard-budget cost, with matching return-time and reciprocal-frequency exponents.

The key distinction is that strict stationary-rate comparisons are decidable through finite certificates, whereas equal-rate competition may encode computationally irreducible behavior.

## Main methods

- **Occupation relaxation and coupling:** relate the single-arm linear relaxation, hard-quota optimum, and stationary occupation measure; prove a quantitative relaxation gap and a criterion based on mass outside optimal actions.
- **Stationary large deviations:** use the multinomial entropy action, positive-length passage costs, and directed spanning-tree costs to compare the stationary probabilities of recurrent orbits.
- **Computability reduction:** encode computable sequences in a fixed finite rational arm via piecewise-affine population dynamics and effective transfer estimates, preserving positivity, strict indexability and distinct indices.
- **Priority intervention:** use a trigger rule and barrier/return-time estimates to obtain matching reward and intervention-frequency bounds.

The results do not assert undecidability for every restless bandit or every rate tie. The impossibility and recovery results concern the constructed arm; the positive criteria have the hypotheses in the paper. Finite population chains remain exactly computable.

## Lean formalization

**31 exact results** verified through seven independent CI groups.

| Scope | Formalized results |
| --- | --- |
| 8 main theorems | 1.1, 1.2, 2.1, 3.6, 4.2, 7.1, 8.1, 8.2 |
| 9 numbered supporting results | Lemmas 2.2, 2.3, 3.3, 3.4; Propositions 3.1, 4.3; Corollaries 3.7, 3.8, 6.1 |
| 4 aggregate statements | Positive theory, common fixed arm, principal and supporting results |
| 10 additional clauses | Finite and population laws, effective evaluation, extrema, model checks, compilation and queue laws, relaxation comparison, slack and strict certificates |

The [exact theorem correspondence](formalization/STATEMENT-CORRESPONDENCE.tsv) identifies every proposition, proof and CI configuration. [Formalization details and scope](formalization/README.md). The workflow checks the Lean default kernel, Con-Ron and NanoDa under the pinned Palomar-standard profile.

## Reproduction and license

The [complete article](article/README.md) includes the LaTeX source and deterministic finite computations. Verify checksums and build from the article directory:

```sh
sha256sum -c SHA256SUMS
cd article
sha256sum -c SHA256SUMS
sh build.sh
python3 -B supplement/reproduce.py
```

The computational checks supplement the analytic proofs. The paper is [CC BY 4.0](PAPER-LICENSE); original code is [Apache-2.0](LICENSE). [License scope](LICENSE-SCOPE.md) · [Third-party notices](formalization/NOTICE).

Related but distinct: [Whittle index policies at singular equilibria](https://github.com/h-lu/whittle-index-singular-equilibrium).
