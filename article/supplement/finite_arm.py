"""Rational unit test for the delayed-effects construction and ranking.

This instance tests the delayed-effects template with shorter memory, other
slopes and no interpreter, in particular no claim about its asymptotic gap.
The rows are stored as a common positive reset plus a sparse survival law.
"""

from fractions import Fraction as F
from math import lcm

ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
EPS = F(1, 2**18)
RHO = ONE - 64 * EPS
DELTA = F(1, 25000)
BETA = DELTA / 32
QUOTA = HALF + EPS * BETA
M = 5
L = 2
P = 2 * M * L
ALPHA = (1 + 2 * DELTA) / M
CONTROLLERS = ("D1", "D0", "C1", "C2")
WIDTHS = (F(4), F(8), F(1, 5), F(4, 5))
REFERENCE = (1, 1, 0, 0)
RESERVOIRS = ("high reservoir", "low reservoir")
EXTRA = "extra low"
assert RHO ** (P + 1) > F(99, 100)


def clip(x, upper=ONE):
    return min(upper, max(ZERO, x))


def slope(i, k):
    if i == 0:
        return {1: F(1, 8), 3: F(-1, 8)}.get(k, ZERO)
    if i == 1:
        return ZERO
    if k % L == 0:
        return -ALPHA if k <= M * L else ZERO
    return F(1, 9) if i == 2 else F(1, 10)


def birth(i, action):
    """A common uniform threshold law, including the effect of survival."""
    levels = []
    for k in range(1, P + 1):
        reference = HALF
        if i >= 2 and k % L == 0 and k <= M * L:
            reference += ALPHA / (2 * RHO**k)
        levels.append(reference + (action != REFERENCE[i]) * slope(i, k) / RHO**k)
    assert 0 < min(levels) <= max(levels) < 1
    knots = sorted(set(levels + [ZERO, ONE]))
    family = (i, -1 if i == 1 else action)
    law = {}
    for a, b in zip(knots, knots[1:]):
        word = tuple(int((a + b) / 2 < level) for level in levels)
        law[(family, word, 0)] = b - a
    assert sum(law.values()) == 1
    return law


def complement(position):
    family, word, age = position
    return family, tuple(1 - bit for bit in word), age


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True) if a and b), ZERO)


class Arm:
    def __init__(self):
        births = {(i, a): birth(i, a) for i in range(4) for a in range(2)}
        words = set()
        for law in births.values():
            for state in law:
                words.add(state[:2])
                words.add(complement(state)[:2])
        positions = sorted((family, word, j)
                           for family, word in words for j in range(P))
        self.states = list(CONTROLLERS) + list(RESERVOIRS) + [EXTRA] + positions
        self.idx = {z: j for j, z in enumerate(self.states)}
        self.size = len(self.states)
        self.hi, self.lo = map(self.idx.get, RESERVOIRS)
        self.high = [self.hi] + [self.idx[z] for z in positions if z[1][z[2]]]
        self.low = [self.lo, self.idx[EXTRA]] + [
            self.idx[z] for z in positions if not z[1][z[2]]]

        def family_order(j):
            state = self.states[j]
            action = -1 if isinstance(state, str) else state[0][1]
            return {1: 0, -1: 1, 0: 2}[action], j

        self.high.sort(key=family_order)
        self.low.sort(key=family_order)
        self.order = self.high + list(range(4)) + self.low
        assert sorted(self.order) == list(range(self.size))

        self.reset = [ZERO] * self.size
        self.reset[:4] = [EPS * w for w in WIDTHS]
        self.reset[self.idx[EXTRA]] = 12 * EPS
        for j in self.high + self.low:
            if j != self.idx[EXTRA]:
                self.reset[j] += 35 * EPS / (len(positions) + 2)
        ell = self.low[0]
        assert family_order(ell)[0] == 0
        self.reset[ell] += 2 * EPS
        self.reset[self.idx[complement(self.states[ell])]] += 2 * EPS
        assert min(self.reset) > 0 and sum(self.reset) == 64 * EPS

        self.survive = []
        for j, z in enumerate(self.states):
            if j < 4:
                rows = [births[j, a] for a in range(2)]
            elif z == EXTRA:
                rows = [births[1, 1]] * 2
            elif z in RESERVOIRS or z[2] == P - 1:
                rows = [dict.fromkeys(RESERVOIRS, HALF)] * 2
            else:
                rows = [{(z[0], z[1], z[2] + 1): ONE}] * 2
            assert all(sum(law.values()) == ONE for law in rows)
            self.survive.append([{self.idx[k]: prob for k, prob in law.items()}
                                 for law in rows])
        self.nu = [ZERO] * self.size
        self.nu[:4] = [F(2), ZERO, F(-1), F(-2)]
        for rank, j in enumerate(self.high):
            self.nu[j] = 5 - F(rank, self.size)
        for rank, j in enumerate(self.low):
            self.nu[j] = -4 - F(rank, self.size)
        ordered = [self.nu[j] for j in self.order]
        assert all(a > b for a, b in zip(ordered, ordered[1:]))
        self.active_reward = self.nu.copy()
        self.prefix = self.high + [0, 1]

    def apply(self, x, active):
        """Advance any signed state, including a zero-sum perturbation."""
        total = sum(x)
        y = [total * mass for mass in self.reset]
        for j, mass in enumerate(x):
            if not mass:
                continue
            if j < 4:
                steps = [(0, mass - active[j]), (1, active[j])]
            else:
                steps = [(0, mass)]
            for action, amount in steps:
                factor = RHO * amount
                if factor:
                    for i, weight in self.survive[j][action].items():
                        y[i] += factor if weight == ONE else weight * factor
        return y

    def reference(self, x):
        return self.apply(x, [x[i] * REFERENCE[i] for i in range(4)])

    def activate(self, x):
        remaining = QUOTA
        a = [ZERO] * self.size
        for j in self.order:
            a[j] = min(x[j], remaining)
            remaining -= a[j]
        assert not remaining and sum(a) == QUOTA
        return a

    def check_prices(self):
        """Verify every slope and all prefix inequalities for all charges."""
        minimum = ONE
        slopes_checked = 0
        for i in range(4):
            delta = [ZERO] * self.size
            for action, sign in [(0, -1), (1, 1)]:
                for j, prob in self.survive[i][action].items():
                    delta[j] += sign * RHO * prob
            theta = [ZERO] * self.size
            for k in range(1, P + 1):
                assert not any(delta[:4]) and sum(delta) == 0
                seen = sum(delta[j] for j in self.high)
                assert seen == (-1 if i < 2 else 1) * slope(i, k)
                slopes_checked += 1
                theta = [a + b for a, b in zip(theta, delta, strict=True)]
                delta = self.apply(delta, [ZERO] * 4)
            assert not any(delta)
            partial = ONE
            for j in self.high + self.low:
                partial += theta[j]
                minimum = min(minimum, partial)
                assert partial > 0
            assert partial == ONE
            self.active_reward[i] -= sum(theta[j] * (self.nu[j] - self.nu[i])
                                         for j in self.high)
            root = self.active_reward[i] - self.nu[i] + sum(
                theta[j] * max(ZERO, self.nu[j] - self.nu[i])
                for j in self.high + self.low)
            assert root == 0
        return slopes_checked, minimum

    def verify_bellman(self, price):
        """Compute the bias independently by backward reward iteration."""
        use = [int(value > price) for value in self.nu]
        immediate = [a * (r - price) for a, r in zip(use, self.active_reward, strict=True)]
        h = [ZERO] * self.size
        # Remove the common reset expectation at every step.  This only
        # changes the additive normalization of the relative value vector.
        for _ in range(P + 1):
            h = [immediate[i] + RHO * sum(prob * h[j]
                                           for j, prob in self.survive[i][a].items())
                 for i, a in enumerate(use)]
            base = h[self.lo]
            h = [v - base for v in h]
        common = dot(self.reset, h)
        gain = None
        for i in range(self.size):
            alternatives = []
            for action in (0, 1):
                alternatives.append(action * (self.active_reward[i] - price) + common
                                    + RHO * sum(prob * h[j]
                                                for j, prob in self.survive[i][action].items()))
            gap = alternatives[1] - alternatives[0]
            assert (gap > 0) == (price < self.nu[i])
            assert (gap < 0) == (price > self.nu[i])
            value = max(alternatives) - h[i]
            if gain is None:
                gain = value
            assert value == gain
        return gain

    def get_invariant(self):
        x = [ZERO] * self.size
        x[self.hi] = ONE
        for _ in range(P + 1):
            x = self.reference(x)
        assert self.reference(x) == x and sum(x) == 1 and min(x) > 0
        assert sum(x[i] for i in self.prefix) - HALF == EPS * DELTA
        a = self.activate(x)
        assert a[0] == x[0] and x[1] - a[1] == EPS * (DELTA - BETA)
        assert not a[2] and not a[3] and self.apply(x, a) == x
        assert dot(self.active_reward, a) == self.verify_bellman(ZERO)
        return x

    def filter_test(self, pi):
        """Change actual widths and reconstruct the preclip in two ways."""
        # The row H Q^k is needed only against signed perturbations supported
        # on the four controllers and two reservoirs.
        support = tuple(range(4)) + (self.hi, self.lo)
        high = set(self.high)
        row = [F(int(j in high)) for j in range(self.size)]
        rows = []
        for _ in range(P):
            common = dot(row, self.reset)
            row = [common + RHO * sum(prob * row[j] for j, prob in
                                      self.survive[i][REFERENCE[i] if i < 4 else 0].items())
                   for i in range(self.size)]
            rows.append({i: row[i] for i in support})

        state = pi.copy()
        history = []
        omission_counts = [0, 0, 0, 0]
        dates = 3 * P
        for t in range(dates):
            # The alternating test gives full C on even dates and a
            # partially passive D1 on odd dates.  Width errors are additional
            # to a signed displacement between the two reservoir states.
            y = F(-21, 20) if t % 2 == 0 else F(9 + (t % 3), 1) + F(1, 10)
            eta = {i: EPS * F((i + 2) * ((t + i) % 5 - 2), 1000) for i in range(4)}
            pre = sum(state[i] for i in self.prefix) - QUOTA
            eta[self.hi] = EPS * y - pre - eta[0] - eta[1]
            eta[self.lo] = -sum(eta.values())
            for i, value in eta.items():
                state[i] += value
            assert sum(state) == ONE and min(state) > 0
            choices = self.activate(state)
            assert (choices[2] + choices[3] ==
                    (state[2] + state[3] if t % 2 == 0 else ZERO))
            passive = state[0] - choices[0]
            direct = sum(state[j] for j in self.high) + state[0] - QUOTA
            assert passive == clip(direct, state[0])

            # Use means for C, actual amounts for D, and the signed filter.
            base = EPS * (DELTA - BETA - WIDTHS[1])
            lagged = c_widths = d_actual_minus_nominal = ZERO
            for k, (date, zeta, amount, nominal) in enumerate(reversed(history[-P:]), 1):
                if date % 2 == 0:
                    base += EPS * sum(WIDTHS[i] * slope(i, k) for i in (2, 3))
                    c_widths += sum(zeta[i] * slope(i, k) for i in (2, 3))
                base += amount * slope(0, k)
                lagged += sum(rows[k - 1][i] * zeta[i] for i in support)
                d_actual_minus_nominal += (amount - nominal) * slope(0, k)
            current = eta[0] + eta[self.hi]
            assert base + current + lagged + c_widths == direct
            for j, value in enumerate((current, lagged, c_widths, d_actual_minus_nominal)):
                omission_counts[j] += int(value != 0)
            nominal = EPS * clip(y - WIDTHS[1], WIDTHS[0])
            history.append((t, eta, passive, nominal))
            state = self.apply(state, choices)
        assert min(omission_counts) > 0
        return {
            "dates": dates,
            "exact_preclips": dates,
            "errors_if_omitted": dict(zip(
                ("current", "positive_lags", "full_C_widths", "actual_D_widths"),
                omission_counts, strict=True)),
        }

    def delay_test(self, pi):
        # Signed reservoir displacements impose a chosen reading without any
        # direct effect after the next step.  All cuts use the same quota.
        targets = [F(x) for x in ("-1.02", "-1", "-0.77", "-0.2", "-0.11",
                                  "0", "0.003", "8", "8.1", "11.6", "12", "12.2")]
        actual = pi.copy()
        past = []
        denominator = QUOTA.denominator
        cases = 0
        for y in targets * 3:
            pre = (sum(actual[i] for i in self.prefix) - QUOTA) / EPS
            rhs = DELTA - BETA
            for k, before in enumerate(reversed(past[-P:]), 1):
                v = clip(-before)
                rhs += slope(0, k) * clip(before - 8, F(4))
                rhs += slope(2, k) * min(v, WIDTHS[2])
                rhs += slope(3, k) * max(ZERO, v - WIDTHS[2])
            assert rhs == pre
            displacement = EPS * (y - pre)
            actual[self.hi] += displacement
            actual[self.lo] -= displacement
            assert min(actual) > 0
            choices = self.activate(actual)
            denominator = lcm(denominator, *(v.denominator for v in actual))
            assert all((denominator * value).denominator == 1 for value in choices)
            assert choices[2] + choices[3] == EPS * clip(-y)
            assert actual[0] - choices[0] == EPS * clip(y - 8, F(4))
            past.append(y)
            actual = self.apply(actual, choices)
            cases += 1
        return cases, len(str(denominator))


def run():
    arm = Arm()
    slopes, margin = arm.check_prices()
    pi = arm.get_invariant()
    charges = [ZERO, F(-5), F(-2), F(-1), -HALF, HALF, F(2), F(5), arm.nu[arm.low[0]]]
    for charge in charges[1:]:
        arm.verify_bellman(charge)
    dates, digits = arm.delay_test(pi)
    return {
        "states": arm.size,
        "smallest_reset_mass": str(min(arm.reset)),
        "controller_lag_projections": slopes,
        "minimum_prefix_margin": str(margin),
        "bellman_charges": list(map(str, charges)),
        "decisions_checked_per_charge": 2 * arm.size,
        "fixed_point_reading": str(DELTA - BETA),
        "rational_path_dates": dates,
        "innovation_filter": arm.filter_test(pi),
        "common_grid_population_decimal_digits": digits,
    }


if __name__ == "__main__":
    print(run())

