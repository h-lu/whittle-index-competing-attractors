"""Exact checks on the three-state budget comparison.

The population calculation concerns the single size N=7 with K=3.
The two budget-window inequalities are checked separately.
"""

from fractions import Fraction as F
from itertools import permutations
from math import comb

from recovery import ONE, ZERO, bias, dot, invariant, solve


T = F(1, 8)
P = F(17, 36)
LOW, HIGH = F(9, 28), F(37, 56)
LEFT = F(13, 32)
V0 = (F(1, 20), F(1, 10), F(67, 70))
V1 = (V0[0], F(9, 10), V0[2])
REWARDS = (ONE, F(-4, 9), F(-1, 3))


def split(w):
    return w, T * (1 - w), (1 - T) * (1 - w)


def index_intervals(rewards=REWARDS, prices=(ONE, ZERO, F(-1, 3))):
    # Compute the two coefficients of the affine advantage under a policy
    # by evaluating its Poisson equation at prices 0 and 1.
    cuts = (None, *reversed(prices), None)
    for left, right in zip(cuts, cuts[1:]):
        rule = tuple(int(left is None or w > left) for w in prices)
        kernel = tuple(split((V0, V1)[a][i]) for i, a in enumerate(rule))
        pi = invariant(kernel)
        adv = []
        for v in (ZERO, ONE):
            reward = [(rewards[i] - v) * a for i, a in enumerate(rule)]
            h = bias(kernel, reward, dot(reward, pi))
            adv.append([rewards[i] - v + dot(split(V1[i]), h) - dot(split(V0[i]), h)
                        for i in range(3)])
        for i, activate in enumerate(rule):
            sign = (2 * activate - 1)
            value, slope = adv[0][i], adv[1][i] - adv[0][i]
            for point, direction in ((left, -1), (right, 1)):
                if point is None:
                    assert sign * direction * slope > 0
                else:
                    delta = sign * (value + slope * point)
                    assert delta >= 0 and ((delta == 0) == (point == prices[i]))
    return list(map(str, prices))


def geometry():
    assert invariant(tuple(map(split, V0))) == split(P)
    assert V1[1] - V0[1] == F(4, 5)
    assert T * V0[1] + (1 - T) * V0[2] == F(17, 20)
    assert V0[2] - V0[1] + V1[1] - V0[1] < 2
    for w in (*V0, *V1):
        assert w * (1 - w) > F(1, 25) and min(w, 1 - w) > F(1, 100)
    delta = F(1, 100_000)
    figure = []
    for q in (LEFT, LEFT + delta, F(7, 16), P - delta, P):
        s = (q - T) / (1 - T)
        u = F(16, 7) * q - F(17, 28)

        def image(x):
            return dot(V0, split(x)) + (V1[1] - V0[1]) * min(T * (1 - x), max(ZERO, q - x))

        assert image(LOW) == HIGH and image(HIGH) == LOW
        assert image(u) == F(17, 20) + F(4, 5) * q - F(8, 5) * u
        assert image(image(u)) == u and image(P) == P
        assert LOW <= s <= u <= q <= P <= image(u) <= HIGH
        assert u - LOW == F(16, 7) * (q - LEFT) and P - u == F(16, 7) * (P - q)
        if q == P - delta:
            assert s - LOW > F(1, 25)
        if q == F(7, 16):
            assert s == F(5, 14) and u == F(11, 28) and image(F(1, 2)) > q
            abscissas = (F(28, 100), LOW, s, u, q, P, F(1, 2))
            changes = [image(image(x)) - x for x in abscissas]
            assert changes == [F(29, 2500), 0, F(-1, 100), 0, F(1, 80), 0, F(-1, 100)]
            figure = [[str(x), str(y)] for x, y in zip(abscissas, changes, strict=True)]
    jump = F(16, 7) * delta
    assert jump < F(1, 100)
    high_cost = 25 * jump**2
    margin = F(1, 10**6)
    assert high_cost < margin
    step_error = F(1, 500)
    safe_radius = 3 * step_error / (1 - F(4, 5))
    lower_exit = step_error**2 / 2
    assert safe_radius == F(3, 100) < P - LEFT - delta
    assert lower_exit > margin
    radius = F(1, 25)
    assert HIGH - P > radius and P - LOW > radius
    assert F(9, 10) * radius + 3 * radius / 30 == radius
    assert radius**2 / 1800 > high_cost
    return {"indices": index_intervals(), "second_iterate_minus_identity": figure,
            "small_jump_cost_upper": str(high_cost),
            "lower_window_exit_lower": str(lower_exit),
            "upper_window_exit_lower": str(radius**2 / 1800)}


def compositions(total):
    return tuple((i, j, total - i - j)
                 for i in range(total + 1) for j in range(total + 1 - i))


N, K = 7, 3
STATES = compositions(N)
ACTIONS = tuple(tuple(a for a in compositions(K) if all(ai <= xi for ai, xi in zip(a, x)))
                for x in STATES)
ORDER = tuple(range(3))


def priority(x, order):
    z = [0] * 3
    available = K
    for i in order:
        z[i] = min(x[i], available)
        available -= z[i]
    assert sum(z) == K
    return tuple(z)


def count_row(x, action):
    # Enumerate the law of the number in state 1 by convolution of
    # nonidentical Bernoulli distributions, then split the other arms.
    coeff = [ONE]
    for state in ORDER:
        for v, count in ((V1, action[state]), (V0, x[state] - action[state])):
            w = v[state]
            for _ in range(count):
                coeff = [(1 - w) * a + w * b for a, b in
                         zip(coeff + [ZERO], [ZERO] + coeff, strict=True)]
    result = tuple(coeff[i] * comb(N - i, j) * T**j * (1 - T)**k for i, j, k in STATES)
    assert sum(result) == 1 and min(result) > 0
    return result


def full_convolution(x, action):
    # Independent check of the conditional splitting formula.
    mass = {(0, 0, 0): ONE}
    for i in ORDER:
        for a in range(x[i]):
            row = split(V1[i] if a < action[i] else V0[i])
            new = {}
            for y, p in mass.items():
                for j in ORDER:
                    point = tuple(y[k] + int(j == k) for k in ORDER)
                    new[point] = new.get(point, ZERO) + p * row[j]
            mass = new
    return tuple(mass[z] for z in STATES)


def reduced_stationary(kernel):
    # After one step the two low coordinates conditional on the high
    # count have a fixed binomial law, so we can solve an 8-state chain.
    prob_low = tuple(comb(N - i, j) * T**j * (1 - T)**k for i, j, k in STATES)
    high_blocks = [[s for s, x in enumerate(STATES) if x[0] == i] for i in range(N + 1)]
    projected = [[sum(row[s] for s in block) for block in high_blocks] for row in kernel]
    reduced = [[sum(prob_low[s] * projected[s][i] for s in block)
                for i in range(N + 1)] for block in high_blocks]
    pi = invariant(reduced)
    law = tuple(pi[x[0]] * prob_low[s] for s, x in enumerate(STATES))
    assert tuple(dot(law, c) for c in zip(*kernel)) == law
    return law


def tree_law(p):
    """Enumerate the three directed trees toward each root."""
    weights = []
    for i in ORDER:
        a, b = [j for j in ORDER if i != j]
        weights.append(p[a][i] * p[b][i] + p[a][b] * p[b][i] + p[a][i] * p[b][a])
    return tuple(w / sum(weights) for w in weights)


def geometric_visits(q):
    """Compute sum of 2^(-k) Q^k for k>=1 by (2I - Q) P = Q."""
    a = tuple(tuple(2 * int(i == j) - q[i][j] for j in ORDER) for i in ORDER)
    p = tuple(zip(*(solve(a, col) for col in zip(*q))))
    assert all(min(row) > 0 and sum(row) == 1 for row in p)
    for i in ORDER:
        for j in ORDER:
            assert 2 * p[i][j] == q[i][j] + dot(p[i], (row[j] for row in q))
    return p


def trace_check(kernel, pi):
    # One point each at three distinct high counts. The representatives
    # serve only as a test of finite identities.
    selected = (STATES.index((3, 1, 3)), STATES.index((2, 1, 4)), STATES.index((5, 0, 2)))
    left = tuple(s for s in range(len(STATES)) if s not in selected)
    matrix = [[int(s == j) - kernel[s][j] for j in left] for s in left]
    new_visits = []
    for j in selected:
        hitting = solve(matrix, [kernel[s][j] for s in left])
        new_visits.append(tuple(kernel[s][j] + dot(hitting, [kernel[s][v] for v in left])
                                for s in selected))
    p = tuple(zip(*new_visits))
    assert all(sum(row) == 1 and min(row) > 0 for row in p)
    mass = sum(pi[i] for i in selected)
    assert invariant(p) == tuple(pi[i] / mass for i in selected)
    mixture = geometric_visits(p)
    assert p != mixture
    assert invariant(p) == tree_law(p) == invariant(mixture) == tree_law(mixture)

    test = tuple(F(x[0]**2 + 3*x[2]) for x in STATES)
    occupation = solve(matrix, [test[s] for s in left])
    totals = [test[s] + dot(occupation, [kernel[s][v] for v in left]) for s in selected]
    assert dot(totals, [pi[s] for s in selected]) == dot(test, pi)
    return {"points": [STATES[s] for s in selected], "tree_formula": True,
            "geometric_visits_different_same_tree_law": True, "return_identity": True}


def population():
    original = tuple(priority(x, ORDER) for x in STATES)
    rows, costs = {}, {}
    quota = F(K, N)
    for s, x in enumerate(STATES):
        for z in ACTIONS[s]:
            rows[s, z] = count_row(x, z)
            assert rows[s, z] == full_convolution(x, z)
            costs[s, z] = (F(13, 9) * z[1] + F(4, 3) * z[2]) / N
            assert costs[s, z] == quota - dot(z, REWARDS) / N

    def evaluate(policy):
        mat = tuple(rows[s, a] for s, a in enumerate(policy))
        current = tuple(costs[s, a] for s, a in enumerate(policy))
        law = reduced_stationary(mat)
        return mat, current, law, dot(law, current)

    base, current, pi, loss = evaluate(original)
    h = bias(base, current, loss)
    advantage = {(s, z): h[s] - dot(row, h) + loss - costs[s, z]
                 for (s, z), row in rows.items()}
    assert all(advantage[s, z] == 0 for s, z in enumerate(original))
    assert max(advantage.values()) <= max(h) - min(h) + loss
    controls = {tuple(priority(x, order) for x in STATES) for order in permutations(ORDER)}
    edits = {original[:s] + (z,) + original[s+1:] for s, z in rows if z != original[s]}
    controls.update(edits)

    # Fixed-size average-cost policy iteration. Stop only at a solution
    # of every Bellman inequality, retaining a current minimizer on ties.
    candidate = original
    seen = set()
    while True:
        assert candidate not in seen
        seen.add(candidate)
        mat, now, law, best = evaluate(candidate)
        hh = bias(mat, now, best)
        full = {(s, z): costs[s, z] + dot(row, hh) for (s, z), row in rows.items()}
        mins = [min(a, key=lambda z: full[s, z]) for s, a in enumerate(ACTIONS)]
        if all(full[s, z] == hh[s] + best for s, z in enumerate(mins)):
            assert all(value >= hh[s] + best for (s, z), value in full.items())
            break
        candidate = tuple(z if full[s, z] < hh[s] + best else candidate[s]
                          for s, z in enumerate(mins))
    controls.update(seen)
    best_ratio = None
    opposite_fails = 0
    for control in sorted(controls):
        _, _, law, cost = evaluate(control)
        reward = dot(law, tuple(dot(z, REWARDS) / N for z in control))
        gain = reward - (quota - loss)
        freq = dot(law, [z != w for z, w in zip(control, original, strict=True)])
        value = dot(law, [advantage[s, z] for s, z in enumerate(control)])
        assert best <= cost and reward == quota - cost and gain == value
        assert gain <= freq * max(advantage.values())
        if freq:
            best_ratio = max(best_ratio, gain / freq) if best_ratio is not None else gain / freq
        opposite_fails += int(gain != -value)
    assert best_ratio == max(advantage.values()) > 0
    assert 0 < best < loss
    switched = tuple(priority(x, (0, 2, 1)) for x in STATES)
    _, _, _, other_cost = evaluate(switched)
    assert best <= other_cost
    return {"N": N, "K": K, "grid_size": len(STATES), "feasible_pairs": len(rows),
            "single_state_edits": len(edits), "policies_tested": len(controls),
            "bellman_policies": len(seen), "inequalities_verified_at_optimum": len(rows),
            "wrong_sign_disagreements": opposite_fails,
            "maximum_slope_matches_single_edit": True,
            "loss_optimum": str(best), "loss_priority": str(loss),
            "loss_swapped": str(other_cost), "gap": str(loss - best),
            "initial_gain_per_intervention": str(best_ratio),
            "trace": trace_check(base, pi)}


def run():
    return {"inequalities": geometry(), "finite_chain": population()}


if __name__ == "__main__":
    print(run())
