# Competing attractors and the asymptotic optimality of Whittle's index policy

Haibo Lu · Shanghai Institute of Technology

[Read the paper](output/pdf/whittle.pdf) · [LaTeX source](manuscript/whittle.tex) · [References](manuscript/references.tex) · [Scope and self-check](checks/self-audit.md)

The paper asks which recurrent orbits of a fixed priority order receive appreciable stationary mass when the number of arms grows. The comparison is with the best causal policy activating exactly the prescribed number of arms on every date. The time average is taken first. The main text ends on page 38. The AI-use statement is on page 38, the references occupy pages 38–40, and Appendices A–G occupy pages 40–90.

| Question | Where to read |
|---|---|
| What can be checked directly from the arm and quota? | Theorem 2.1 and Section 3, including a three-state application on pages 14–16 |
| What can happen when two stationary rates tie? | Theorems 1.1 and 1.2, the reduction in Section 4 and the fixed-arm construction in Sections 5–6 |
| Which finite counts enter the comparison? | The clipped readings on page 27 and equations (E.10)–(E.13) on page 74. Page 82 relates the observed width to the phases in (E.19) and (F.1). |
| How does a first crossing determine the destination? | The chronology on page 30, Figure 5 on page 67, the exact windows after (D.23) on page 68, Proposition D.8 and Appendix E |
| How often must priorities change to recover the gap on this arm? | Theorems 7.1, 8.1 and 8.2 on pages 33–37. Page 36 distinguishes the gain over Whittle from the cost of the hard quota. Appendix G gives the return, cost and passage estimates. |
| What is still open? | Section 9 |

## Build and check

From the unpacked `article` directory, on a system with a POSIX shell, a recent full TeX Live installation and Python 3.10 or newer, run

```sh
sha256sum -c SHA256SUMS
sh build.sh
python3 -B supplement/reproduce.py
```

The first command checks the supplied files before rebuilding. The second runs pdfLaTeX three times with shell escape disabled. It writes intermediate files to `build/paper/` and replaces `output/pdf/whittle.pdf`. The five figures use TikZ. The bibliography is included in the source. Neither external graphics nor BibTeX is needed. The build uses Latin Modern, the AMS packages, geometry, aliascnt, microtype, booktabs, enumitem, array, PGF/TikZ, hyperref and cleveref. A different TeX distribution or set of fonts can change the PDF digest and pagination.

The third command uses the Python standard library to recompute all finite checks and compare them with `supplement/results.json`. The [supplement guide](supplement/README.md) specifies the exact instances and the meaning of each check. No external data, random seed, private drafts or online services are needed.

The general stationary comparison has explicit hypotheses. The impossibility theorem is an existence result for one fixed, large, finite arm. Its construction is given by formulas and terminating searches. The code tests the three-state example and selected finite ingredients. It does not construct the full transition matrix of the large arm. The [source notes](checks/literature.md) document the versions used for comparisons with earlier work.
