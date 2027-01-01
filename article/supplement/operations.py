"""Finite exact checks of the slot assignment, launch and digital operations."""

from collections import deque
from fractions import Fraction as F
from itertools import product
from math import isqrt

ZERO, ONE = F(0), F(1)


def clip(value):
    return min(ONE, max(ZERO, value))


def minimum(a, b):
    return clip(a - clip(a - b))


def maximum(a, b):
    return clip(b + clip(a - b))


def routing(size):
    """Check an overcomplete list, with every nonself edge in both directions."""
    slots = [0] + [j + (2 * size + 1) * j * j for j in range(1, size + 1)]
    b = 2 * max(slots) + 1
    length = 2 * b
    sums = {(a + c) % b for i, a in enumerate(slots) for c in slots[i:]}
    assert len(sums) == len(slots) * (len(slots) + 1) // 2
    differences = {(u - v) % b for u in slots for v in slots}
    assert len(differences) == len(slots) * (len(slots) - 1) + 1
    lags = {}
    for sender in slots[1:]:
        for receiver in slots:
            if sender == receiver:
                continue
            for opposite in range(2):
                lag = length + opposite * b + receiver - sender
                assert 0 < lag <= 2 * length
                residue = lag % length
                assert residue not in lags
                lags[residue] = (sender, receiver, opposite)
                for other in slots:
                    hit = (other + lag) % b in slots
                    assert hit == (other == sender)
                for origin in (0, b):
                    t = origin + sender + lag
                    assert t % length == (origin + opposite * b + receiver) % length
                    assert t // length == 1 + (origin == b and opposite == 1)
    spare = []
    for lag in range(1, b):
        if lag not in differences:
            spare.append(lag)
        if len(spare) > len(lags):
            break
    assert len(spare) > len(lags)
    assert not any((lag + r) % b in slots for lag in spare for r in slots)
    # The same reserved phase shifts every slot in either half of the
    # period by a blank lag after the one-date interchange.
    for a in spare:
        for r in slots:
            for lift in (0, b):
                delay = (r + lift - a) % length
                assert delay % b not in slots and 0 < delay < length
                assert delay + (2 * 1000 - 1) * length <= 2 * 1000 * length
    return {"slots": size, "period": length, "distinct_lags": len(lags),
            "blank_delays_checked": len(spare) * len(slots) * 2,
            "reserved_lags": len(spare)}


def stack(bits):
    value = ZERO
    for bit in reversed(bits):
        value = (3 * bit + value) / 4
    return value


def top(x):
    return clip(2 * x - F(1, 2))


def pop(x):
    return clip(4 * x - 3 * top(x))


def stack_test():
    tested = 0
    for size in range(11):
        for bits in product((0, 1), repeat=size):
            x = stack(bits)
            for b in bits:
                assert top(x) == b
                x = pop(x)
            assert x == 0
            tested += 1
    return tested


def queue(stream):
    """One step per list of appended targets, including empty lists."""
    value = ZERO
    waiting = deque()
    arrivals = []
    served = []
    for step, batch in enumerate(stream, 1):
        waiting.extend(batch)
        arrivals.extend(batch)
        last = value
        if waiting:
            v = waiting[0]
            inc = min(abs(value - v), F(1, step))
            value += inc * ((v > value) - (v < value))
            if value == v:
                served.append(waiting.popleft())
        assert abs(value - last) <= F(1, step)
        assert ZERO <= value <= ONE
        assert served == arrivals[:len(served)]
        assert list(waiting) == arrivals[len(served):]
    return value, len(served)


def b_approx(e, s):
    # Lower dyadic approximation of 1/sqrt(2) at precision s+2.
    return F(isqrt(1 << (2 * s + 3)), 1 << (s + 2)) - F(1, 1 << (e + 4))


def doubled(value, count):
    value = clip(value)
    for _ in range(count):
        value = clip(2 * value)
        if value in (ZERO, ONE):
            break
    return value


def decoded(analog, s):
    active = []
    probes = [doubled(analog, h) for h in range(s + 1)]
    for e in range(1, s + 1):
        value = ZERO
        left, right = b_approx(e - 1, s), b_approx(e, s)
        for x in probes:
            if not left < x < right:
                continue  # One of the two clipped differences is exactly zero.
            value = maximum(value, minimum(doubled(x - left, s), doubled(right - x, s)))
        if value:
            active.append((e, value))
    return active


def bands():
    cases = 0
    for e in range(1, 21):
        s = e + 12
        # Middle third of a dyadic approximation, with room on both sides.
        left, right = b_approx(e - 1, s), b_approx(e, s)
        for x in ((2 * left + right) / 3, (left + right) / 2, (left + 2 * right) / 3):
            assert (x + F(1, 2 ** (e + 3))) ** 2 > F(1, 2)
            assert (x + F(1, 2 ** (e + 4))) ** 2 < F(1, 2)
            for h in (0, 3, 11, 32):
                assert decoded(x / 2**h, max(h + 2, s)) == [(e, ONE)]
                cases += 1
    for x in (F(3, 5), F(5, 8), F(3, 4), F(4, 5)):
        assert not decoded(x / 2**30, 50)
        cases += 1
    return cases


def launch():
    cases = 0
    for power in (F(k, 40) for k in range(16, 41)):
        # Inputs are zero before period 0 except the compensated budget reading.
        p = [power] + [ONE] * 12
        switch = [ZERO] + [clip(4 * value - 2) for value in p]
        delayed = [ZERO] + [clip(x + v - 1) for x, v in zip(switch, p)]
        diff = [ZERO] + [clip(x - y + v - 1) for x, y, v in zip(switch, delayed, p)]
        for analog in (F(1, 10**8), F(1, 23), F(1, 4)):
            reader = [ZERO] + [clip(v / 2 - (F(1, 2) - analog) + v - 1) for v in p]
            packets = []
            for k in range(3, 9):
                w, weight = clip(sum(diff[k - 3:k])), diff[k - 2]
                loaded = minimum(w, reader[k])
                assert 0 <= weight <= w
                if weight:
                    assert w == ONE and loaded == analog
                if w:
                    packets.append((k, weight))
            assert len(packets) <= 4 and sum(weight for k, weight in packets) == 1
            assert max(weight for k, weight in packets) >= F(1, 2)
            # Two valid middle packets are exercised at late scales.
            for circuit in (0, 1, 2, 10, 50):
                scale = F(1, 2**circuit)
                for bit in (0, 1):
                    out = max(minimum(scale * bit, 2 * scale * weight)
                              for _, weight in packets)
                    assert out == scale * bit
            cases += 1
    return cases


def scale_clip():
    tests = 0
    for v in (F(0), F(1, 8192), F(3, 8), F(1)):
        for j in range(-23, 24):
            phi = F(j, 8)
            for p in (ZERO, F(1, 7), F(2, 5), ONE):
                out = clip(6 * (clip(phi / 6 + p - 1)
                                - clip((phi - v) / 6 + p - 1)) + p - 1)
                assert 0 <= out <= v
                if p == ONE:
                    assert out == max(ZERO, min(v, phi))
                tests += 1
    return tests


def time_margins():
    tests = 0
    for r in range(8, 129):
        # Base-two logarithms are used throughout this identity.
        gain_margin = F(1, r) - F(1, r + 1) - F(1, 2 * r * (r + 1))
        assert gain_margin == F(1, 2 * r * (r + 1)) > 0
        for log_size in (1000, 10**9, 2**80):
            n = log_size // (2 * (r + 1))
            t = log_size // (2 * r)
            assert n <= t
            s = isqrt(log_size.bit_length() - 1)
            assert 1 << (s * s) <= log_size < 1 << ((s + 1) ** 2)
            tests += 1
    return tests


def run():
    stream = {1: [F(1)], 3: [ZERO, ONE], 9: [F(2, 5)], 14: [F(1, 3), ZERO]}
    final, served = queue(stream.get(j, ()) for j in range(1, 1001))
    assert served == 6 and final == ZERO
    return {
        "routing": [routing(s) for s in (6, 17, 42)],
        "binary_stacks": stack_test(),
        "decoder_probes": bands(),
        "launch_cases": launch(),
        "scaled_clip_cases": scale_clip(),
        "size_checks": time_margins(),
        "queue_steps": 1000,
        "queue_targets_served": served,
    }


if __name__ == "__main__":
    print(run())

