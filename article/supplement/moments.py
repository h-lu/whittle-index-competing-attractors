"""Exact check of the covariance construction on eight observation ages.

This small experiment isolates a single adjustable word.  It retains both
the immediate change in birth covariance and the later contributions from
propagating memory masses.  The second computation sums entire paths.
It does not instantiate the large bandit in the existence theorem.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from typing import NamedTuple

P = 8
COPIES = 64
PAIRS = ((0, 1), (3, 4), (2, 5))  # zero-based ages
BOX = F(1, 20 * COPIES)
HALF = F(1, 2)
ZERO = F(0)
WEIGHTS = ((F(1, 3), ZERO),) * 3 + ((ZERO, F(1, 3)),) * 3 + (
    (F(-1), ZERO),
    (ZERO, F(-1)),
)
# If reset occurs at an observation age, the experiment ends with this sign.
RESET_SIGN = (1, 1, -1, 1, -1, -1, 1, -1)
ORIGIN = (ZERO, ZERO)
Z3 = (ZERO, ZERO, ZERO)


def add(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def scale(factor, vector):
    return tuple(factor * value for value in vector)


def subtract(first, second):
    return add(first, scale(-1, second))


def square(vector):
    x, y = vector
    return x * x, x * y, y * y


def covariance(law):
    """Return the two means and three distinct covariance entries."""
    mean, second, total = ORIGIN, Z3, ZERO
    for weight, point in law:
        assert weight >= 0
        total += weight
        mean = add(mean, scale(weight, point))
        second = add(second, scale(weight, square(point)))
    assert total == 1
    return mean, subtract(second, square(mean))


def fair_words():
    """Binary linear construction of a complement-invariant fair law."""
    dimension = 1 + (P - 1).bit_length()
    leading = 1 << (dimension - 1)
    fair = {}
    for seed in range(1 << dimension):
        word = tuple(((leading + k) & seed).bit_count() % 2 for k in range(P))
        fair[word] = F(1, 1 << dimension)
    assert sum(fair.values()) == 1
    for k, l, j in combinations(range(P), 3):
        for triple in product((0, 1), repeat=3):
            mass = sum(prob for word, prob in fair.items()
                       if (word[k], word[l], word[j]) == triple)
            assert mass == F(1, 8)
    for word, prob in fair.items():
        assert fair[tuple(1 - b for b in word)] == prob
    return fair


FAIR = fair_words()


def changed_words(rho, x):
    """Couple to the reference using at most one downward bit change."""
    mass = defaultdict(F)
    shift = {k: (l, amount) for (k, l), amount in zip(PAIRS, x, strict=True)}
    for word, prob in FAIR.items():
        remaining = F(1)
        for k, bit in enumerate(word):
            if not bit:
                continue
            flip = F(2, COPIES) / rho ** (k + 1)
            if k in shift:
                l, amount = shift[k]
                flip += amount * (2 * word[l] - 1)
            assert flip >= 0
            target = word[:k] + (0,) + word[k + 1:]
            mass[target] += prob * flip
            remaining -= flip
        assert remaining > 0
        mass[word] += prob * remaining
    assert sum(mass.values()) == 1
    for k in range(P):
        marginal = sum(prob * word[k] for word, prob in mass.items())
        assert (marginal - HALF) * rho ** (k + 1) == F(-1, COPIES)
    adjustments = {tuple(sorted(pair)): -amount / 4
                   for pair, amount in zip(PAIRS, x, strict=True)}
    for k, l in combinations(range(P), 2):
        centered_product = sum(prob * (word[k] - HALF) * (word[l] - HALF)
                               for word, prob in mass.items())
        assert centered_product == adjustments.get((k, l), ZERO)
    return mass


def reward(word, k):
    return scale(word[k] - HALF, WEIGHTS[k])


def reset_score(k):
    return scale(RESET_SIGN[k] * HALF, WEIGHTS[k])


def full_path_covariance(words, rho):
    """Enumerate words and first reset time, including no reset."""
    def paths():
        for word, prob in words.items():
            score = ORIGIN
            for k in range(P):
                yield prob * rho**k * (1 - rho), add(score, reset_score(k))
                score = add(score, reward(word, k))
            yield prob * rho**P, score

    return covariance(paths())


class Decomposition(NamedTuple):
    mean: tuple
    birth: tuple
    propagated: tuple


def innovation_covariances(words, rho):
    """Compute birth covariance, then expected one-step memory covariances."""
    first = [(1 - rho, reset_score(0))]
    later = Z3
    for word, prob in words.items():
        value = reward(word, P - 1)
        for k in range(P - 2, -1, -1):
            # At this age the survival event for reaching the state is prior
            # to the new Bernoulli decision to advance to the next position.
            difference = subtract(value, reset_score(k + 1))
            later = add(later, scale(prob * rho**(k + 1) * rho * (1 - rho),
                                     square(difference)))
            value = add(reward(word, k), scale(rho, value),
                        scale(1 - rho, reset_score(k + 1)))
        first.append((rho * prob, value))
    mean, birth = covariance(first)
    result = Decomposition(mean, birth, later)
    assert full_path_covariance(words, rho) == (mean, add(birth, later))
    return result


def slope(rho, x):
    """Difference per unit of passive policy mass at the marked input slot."""
    a = innovation_covariances(FAIR, rho)
    b = innovation_covariances(changed_words(rho, x), rho)
    assert a.mean == b.mean
    birth = subtract(b.birth, a.birth)
    later = subtract(b.propagated, a.propagated)
    return add(birth, later), birth, later


def determinant(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def solve_columns(columns, rhs):
    """Solve a three by three system by replacement of columns."""
    det = determinant(columns)  # determinant is invariant under transpose
    assert det
    solution = tuple(determinant(columns[:j] + [rhs] + columns[j + 1:]) / det
                     for j in range(3))
    assert add(*(scale(x, col) for x, col in zip(solution, columns, strict=True))) == rhs
    return det, solution


def run():
    records = []
    for eps in (ZERO, F(1, 2**20), F(1, 2**24)):
        rho = 1 - 64 * eps
        assert rho ** (P + 1) > F(99, 100)
        at_zero, birth, later = slope(rho, Z3)
        columns = []
        for j in range(3):
            trial = tuple(BOX if i == j else ZERO for i in range(3))
            left, _, _ = slope(rho, trial)
            columns.append(scale(1 / BOX, subtract(left, at_zero)))
        det, solution = solve_columns(columns, scale(-1, at_zero))
        if not eps:
            assert at_zero == Z3 and solution == Z3
            assert columns == [(F(-1, 18), ZERO, ZERO),
                               (ZERO, ZERO, F(-1, 18)),
                               (ZERO, F(-1, 36), ZERO)]
        else:
            assert at_zero != Z3 and later != Z3 and birth != at_zero
        assert max(map(abs, solution)) < BOX, (eps, solution)
        adjusted, direct, propagated = slope(rho, solution)
        assert adjusted == Z3
        if eps:
            assert direct != Z3 and direct == scale(-1, propagated)
        records.append({
            "epsilon": str(eps),
            "determinant": str(det),
            "box_radius": str(BOX),
            "solution": list(map(str, solution)),
            "remaining_three_entries": list(map(str, adjusted)),
            "birth_shift_offsets_nonzero_later_shift": bool(eps),
        })
    return {
        "ages": P,
        "reference_words": len(FAIR),
        "pair_indices_zero_based": PAIRS,
        "cases": records,
    }


if __name__ == "__main__":
    print(run())

