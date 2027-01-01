# Reproducing the finite calculations

The manuscript is a constructive existence proof. No numerical computation is a premise of its theorems. The scripts in this directory exercise specific identities and detect several ways an implementation could give a different answer. They use exact integer and rational arithmetic. They neither enumerate the states of the universal arm nor estimate a limit by running a finite population. No random seed, network connection, or external data is used.

Run from the package root with Python 3.10 or newer and its standard library.

```sh
python3 -B supplement/reproduce.py
python3 -B supplement/reproduce.py --print-json
```

The first command requires every assertion to pass and compares the complete new report with `results.json`. The second prints the newly computed report. The number of array cases counts deterministic inputs, without probability weighting. Each module can also be run by itself.

## The arm and the allocation in Section 3.5

`three.py` uses the three-state data in the text. The four charge intervals include both unbounded intervals. On each, the two coefficients of every action difference are obtained by solving the Poisson equations at charges 0 and 1 for the **same** selector. The code checks the signs at the interval ends, the directions of increase on the unbounded intervals and the exact pattern of ties. It calculates the coordinates for Figure 1 at the budget fraction 7/16 and the jump and exit cost bounds in both budget ranges.

A separate finite calculation takes N = 7, K = 3. This fraction lies in the coexistence interval. It is outside both narrow ranges for which Section 3.5 proves a strict path comparison. For every one of the 150 feasible state and allocation pairs at the 36 count vectors the next-count law is calculated by two convolutions. The optimum is verified against all Bellman inequalities after policy iteration. All six orders, all single-state deviations from the original order and the iterates give 122 distinct policies. For each the code compares its stationary gain with its expected advantage under the bias of the original chain. The reported losses are relative to the one-arm relaxation at 3/7. The gap is the difference between the loss of the original priority and the loss of the optimum. The initial gain per intervention is a right derivative at this one size.

The trace check uses three specified count vectors. The normalized stationary restriction agrees exactly with the stationary laws of the next-visit chain and its geometric mixture, including when those laws are calculated by directed tree sums. The two visit kernels differ. A return occupation identity is tested on a nonconstant function. These are checks of the identities in Section 3.4.

## Delayed effects, prices and innovations in Sections 5 and E.2

`finite_arm.py` constructs a reduced word experiment with 1,967 states, two reservoirs, an extra low state, two D states, two C states and separate word families for responsive actions. It uses a common reset with positive mass everywhere. The check uses m = 5, L = 2 and p = 20, with shorter lags and different off-marker slopes than the universal construction. Only the delayed-effects template and the linear identities are being tested. There is no interpreter in this instance.

* For each of four controllers the code projects the signed action difference at every lag. It checks the strict prefix inequalities and the zeros of the price coefficients. A separate backward reward iteration checks both Bellman alternatives in every state at nine charges, including all controller switch points. The 80 lag projections are separate from these nine price tests.
* Starting from a reservoir, the code applies the reference matrix for p + 1 steps and verifies the invariant vector, the budget split, and the value from the Bellman equation. For 36 prescribed readings it compares the full state update with the delayed scalar expression. Equal and strict cuts, empty and full decisions are included. A common rational grid is used to check integrality. The report gives the number of digits of its denominator, with no enumeration of a population of that size.
* On another 60 dates, signed state discrepancies deliberately change the controller widths. The code reconstructs the exact preclip from innovations and past actions. The four omission counts record how many preclips would differ on dropping the current innovation, its positive-lag projections, the full C width correction, or the distinction between empirical and nominal D amounts, one change at a time.

## Reflection and monotone comparison in Appendix D

`tables.py` tests the reflection for three labels at two sampled dates. The first-date alphabet has two ordered controller types with three paired bit outcomes each, and two complementary memory alternatives. The second-date alphabet records survival or a reset to either controller type or either of the complementary alternatives. All 64,000 arrays are enumerated. The reflection must be an involution with unchanged product weights, unchanged capacities and complemented prefixes, for every possible previous cutoff. All integer budgets from zero to three are included to test the clipping identity at the endpoints too.

The 6,720 arrays where omitting the rank permutation fails concern the *pointwise coupling* on a given array. A failure for a particular coupling leaves the question of equality in law open. The same program checks the rank-loss bound for up to seven shared labels and up to three replaced columns, and the worst allowed prefix change in the integer induction for sizes 5 through 21, one through three sampled lags and one through three replaced labels whenever a quota difference of the specified size fits.

## Slot assignment and digital operations in Section 5 and Appendix B

`operations.py` checks the slot assignment for 6, 17 and 42 slots, using every ordered nonself pair and both lag types. It checks 2,047 binary stacks through length 10, dyadic decoding at 244 probes, the two middle launch packets in 75 input and power cases, clipping at a changing scale, the logarithmic timing margins, and one finite queue trace. These finite checks address the implementation of the operations. The tape simulation, increasing stage lengths and frequency limit are proved in the appendix.

## Covariance adjustment in Appendix F

`moments.py` isolates the linear calculation in the covariance appendix. One test input contributes at eight marked ages. The first three signed receiver weights are (1/3,0), the next three are (0,1/3), and the final two are (−1,0) and (0,−1). A reset at age k ends this test word with a fixed signed score given in the source. Its three-wise independent law has 16 words. Conditional flips implement the desired slopes and three adjustable pair products.

The covariance is evaluated twice, first by complete path enumeration over the word and the first reset time, then by the sum of the birth covariance and expected conditional covariances at later positions. At reset scales 0, 2^−20 and 2^−24 the scripts solve the resulting rational three-by-three system, check the probability box and the vanishing of all three entries. In both positive-reset cases the direct and propagated adjustments after solving are individually nonzero. These values belong to the eight-age calculation. The full proof chooses its own reset scale through strict inequalities and an invertibility test.

## The effect of an intervention in Appendix G

`recovery.py` checks the following scalar estimate in the recovery argument and supplies rational linear algebra for the count-chain tests.

Lemma 7.3(2) bounds the deficit at the primary marker after a single interchange of D₀ and C₁. In the forced part of the argument, m = 1,000 and there are 2m primary samples. With zero deficits before the first sample, the comparison just after (G.3) uses the last **m** samples. From (5.1) and Construction D.7, the pulse is 1/2,500 and the simultaneous upper endpoints for the addition and multiplier are c = 17/40,000 and a = 5,001/5,000,000. These endpoints enlarge the allowed range. They need not be jointly feasible.

At scale U = 10¹², the program takes dₖ = 0 for k ≤ 0 and calculates

```text
d[n] = ceil(U*c + a*sum(d[n-i] for i = 1,...,1000)),   n = 1,...,2000.
```

Nonnegativity of a preserves the upper bound at every step. The code compares the running sum with the direct sum of the last m values before **every** update. Update 1,001 still uses d₁. Update 1,002 is the first to omit it.

| Sample n | Sum used for the update (integer units) | d[n] |
|---:|---:|---:|
| 1,000 | 728,623,677,997 | 1,153,769,403 |
| 1,001 | 729,777,447,400 | 1,154,923,403 |
| 2,000 | 1,558,324,183,172 | 1,983,635,849 |

The maximum of d[n]/U is **1983635849/1000000000000** at sample 2,000. This is a rounded bound on a scalar comparison. Independently, allowing the entire nonnegative past in the unrounded comparison gives the geometric bound c(1 + a)ⁿ⁻¹ < 8c = 0.0034 < 0.004 throughout. The program checks (1 + a)²⁰⁰⁰ < 8 exactly.

The slot tests in `operations.py` also verify that a reserved phase gives blank lags to every slot and its opposite. The proof of later clearance and the uniform stochastic estimates are in Appendix G.
