"""Exhaustive small-array tests for reflection and whole-column comparison.

A two-date alphabet records the variables used by the reflection, without
materializing a long word.  At the second date a reset cancels the earlier
word of that label.  A retained C birth has the paired sampled outcome
(low,low), (low,high), or (high,high), in (active,passive) order.
"""

from itertools import combinations, product


# The C types have weights 1 and 4, and the three outcome types have
# weights 1, 2, 1.  The current high/low alternatives have equal mass.
FIRST = [(t, bucket) for t in ("C1", "C2") for bucket in (0, 1, 2)]
FIRST += [("H", 2), ("L", 0)]
SECOND = ("keep", "C1", "C2", "H", "L")
COMPLEMENT = {"C1": "C1", "C2": "C2", "H": "L", "L": "H", "keep": "keep"}


def order(first):
    return sorted((j for j, (name, b) in enumerate(first) if name.startswith("C")),
                  key=lambda j: (first[j][0], j))


def reflection(first, second, reverse=True):
    # Rematch only the labels that were reset to a controller at date 0.
    # The new label permutation then transports the future reset data too.
    ranking = order(first)
    partner = list(range(len(first)))
    if reverse:
        for i, j in zip(ranking, reversed(ranking), strict=True):
            partner[i] = j
    first_new = tuple((COMPLEMENT[t], 2 - first[partner[i]][1])
                      for i, (t, b) in enumerate(first))
    second_new = tuple(COMPLEMENT[second[j]] for j in partner)
    return first_new, second_new


def weight(first, second):
    value = 1
    for (t, b), later in zip(first, second, strict=True):
        if t == "C2":
            value *= 4
        if b == 1:
            value *= 2
        if later == "C2":
            value *= 4
    return value


def prefixes(first, second):
    indices = order(first)
    capacities = len(indices), sum(t in ("C1", "C2") for t in second)
    # At date zero all non-C indicators are already observed.
    at_zero = sum(t == "H" for t, _ in first)
    prefix_sizes = []
    for k in range(len(indices) + 1):
        active = set(indices[:k])
        prefix = 0
        for i, t in enumerate(second):
            if t == "H":
                prefix += 1
            elif t == "keep":
                prefix += int(first[i][1] > int(i in active))
        prefix_sizes.append(prefix)
    return capacities, at_zero, tuple(prefix_sizes)


def clipped(value, upper):
    return min(upper, max(0, value))


def reflect_all():
    population = 3
    checked = wrong_without_permutation = integer_tests = 0
    for first in product(FIRST, repeat=population):
        for second in product(SECOND, repeat=population):
            new = reflection(first, second)
            assert reflection(*new) == (first, second)
            assert weight(first, second) == weight(*new)
            cap, a, prefix = prefixes(first, second)
            cap2, a2, prefix2 = prefixes(*new)
            assert cap == cap2 and a + a2 == population - cap[0]
            desired = tuple(population - cap[1] - u for u in reversed(prefix))
            assert prefix2 == desired
            naive = prefixes(*reflection(first, second, reverse=False))[2]
            wrong_without_permutation += int(naive != desired)
            for u, v in zip(reversed(prefix), prefix2, strict=True):
                for quota in range(population + 1):
                    assert (cap[1] - clipped(quota - u, cap[1])
                            == clipped(population - quota - v, cap[1]))
                    integer_tests += 1
            checked += 1
    assert wrong_without_permutation > 0
    return checked, integer_tests, wrong_without_permutation


def active_losses():
    # The shared labels, sorted in their unaltered order, can be interlaced
    # anywhere with labels that are only in one of the two C lists.
    tests = 0
    tight = 0
    for r in range(1, 4):
        for common in range(8):
            shared = set(range(common))
            prefix_sets = []
            for extra in range(r + 1):
                for positions in combinations(range(common + extra), common):
                    current = []
                    for k in range(common + extra + 1):
                        current.append({i for i in shared if positions[i] < k})
                    prefix_sets.append(current)
            for before in prefix_sets:
                for after in prefix_sets:
                    for k, active in enumerate(before):
                        # Higher values of the new cutoff only enlarge this set.
                        new_k = max(0, k - r)
                        assert new_k < len(after)
                        lost = len(active - after[new_k])
                        assert lost <= 2 * r
                        tight += int(lost == 2 * r)
                        tests += 1
    assert tight
    return tests, tight


def induction():
    # The worst allowed increase in prefix load determines the worst
    # post-change preclip. Check the resulting count and the 13/20 test.
    tests = 0
    crossing_tests = 0
    for population in range(5, 22):
        for m in (1, 2, 3):
            for r in range(1, 4):
                required = (2 * m + 2) * r
                for k in range(population - required + 1):
                    k2 = k + required
                    for capacity in range(population + 1):
                        for capacity2 in range(max(0, capacity - r),
                                               min(population, capacity + r) + 1):
                            for load in range(population - capacity + 1):
                                load2 = min(population - capacity2, load + (2 * m + 1) * r)
                                u = clipped(k - load, capacity)
                                v = clipped(k2 - load2, capacity2)
                                assert v >= u - r
                                if capacity > r and 20 * u >= 13 * capacity:
                                    assert capacity2 > 0 and 20 * v >= 13 * capacity2
                                    crossing_tests += 1
                                tests += 1
    return tests, crossing_tests


def run():
    arrays, integers, naive_failures = reflect_all()
    rank_tests, tight = active_losses()
    counts, crossings = induction()
    return {
        "two_date_arrays": arrays,
        "integer_reflections": integers,
        "arrays_failing_if_ranks_not_rematched": naive_failures,
        "unchanged_rank_cases": rank_tests,
        "cases_attaining_2r": tight,
        "count_comparisons": counts,
        "crossing_comparisons": crossings,
    }


if __name__ == "__main__":
    print(run())

