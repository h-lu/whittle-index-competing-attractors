"""Exact marker bound and elementary rational linear algebra."""

from fractions import Fraction as F

ZERO = F(0)
ONE = F(1)


def _upper_deficits(m, per_step, alpha, unit):
    """Upper bounds d_1,...,d_{2m} in integer units, with zero prehistory."""
    top = []
    running = 0
    for j in range(2 * m):
        # Before d_{j+1}, the m preceding values end at d_j. Missing terms
        # are zero. Check the running sum independently at every update.
        assert running == sum(top[-m:]), f"memory mismatch at update {j + 1}"
        value = per_step * unit + alpha * running
        upper = -(-value.numerator // value.denominator)
        top.append(upper)
        running += upper
        if j >= m:
            # top[j-m] is d_{j+1-m}. Its last use was in d_{j+1}.
            running -= top[j - m]
    return top


def marker_deficit():
    m = 1000
    pulse = F(2, 5*m)
    width_upper = pulse / 4
    delta_upper = F(1, 10_000)
    alpha_upper = (1 + 2 * delta_upper) / m
    per_step = pulse + width_upper / 4
    envelope = per_step * (1 + alpha_upper) ** (2 * m)
    assert envelope < F(4, 1000)
    assert (1 + alpha_upper) ** (2 * m) < 8

    # Use the two upper endpoints simultaneously and round up at each step.
    unit = 10**12
    top = _upper_deficits(m, per_step, alpha_upper, unit)
    assert F(max(top), unit) < F(4, 1000)
    return {"samples": 2 * m,
            "pulse": str(pulse),
            "deficit_upper_bound_rounded_up": str(F(max(top), unit)),
            "geometric_envelope_below_0.004": True}


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def solve(matrix, rhs):
    """Gauss-Jordan elimination on fractions."""
    n = len(rhs)
    table = [[F(entry) for entry in row] + [F(value)]
             for row, value in zip(matrix, rhs, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, n) if table[i][j])
        table[j], table[i] = table[i], table[j]
        pivot = table[j][j]
        table[j] = [v / pivot for v in table[j]]
        for k in range(n):
            if k != j and table[k][j]:
                factor = table[k][j]
                table[k] = [x - factor * y for x, y in zip(table[k], table[j], strict=True)]
    x = tuple(r[-1] for r in table)
    assert all(dot(r, x) == v for r, v in zip(matrix, rhs, strict=True))
    return x


def invariant(matrix):
    n = len(matrix)
    data = [[matrix[j][i] - int(i == j) for j in range(n)] for i in range(n)]
    prob = solve(data[:-1] + [[ONE] * n], [ZERO] * (n - 1) + [ONE])
    assert min(prob) > 0 and sum(prob) == 1
    assert tuple(dot(prob, c) for c in zip(*matrix)) == prob
    return prob


def bias(matrix, cost, mean):
    n = len(cost)
    # Use h(0)=0 to replace one redundant equation.
    data = [[int(i == j) - matrix[i][j] for j in range(n)] for i in range(n)]
    rhs = [x - mean for x in cost]
    h = solve([[ONE] + [ZERO]*(n-1)] + data[1:], [ZERO] + rhs[1:])
    assert all(dot(r, h) == b for r, b in zip(data, rhs, strict=True))
    return h


def run():
    return {"marker": marker_deficit()}


if __name__ == "__main__":
    print(run())
