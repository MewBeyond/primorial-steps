"""Whole-interval tests by factoring successive terms in the original progressions.

Arb enclosures are used for every comparison. A tie or an undecided
inequality aborts the test. The data concern finite examples only.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json

from flint import arb, ctx
from selection import races, sieve

DIR = Path(__file__).resolve().parents[1] / "checks"
FILE = DIR / "intervals.json"
BITS = 160
START, STOP = 100, 1_000_000
POWERS = (2, 3, 4)
SMALL, LARGE = Fraction(1, 4), 4


def require(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def lower(x, y):
    if x < y:
        return True
    require(x > y, "uncertain or equal endpoints")
    return False


def divisors(limit):
    # Zero means prime, apart from 0 and 1.
    f = array("I", [0]) * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if f[p] == 0:
            for i in range(p*p, limit+1, p):
                f[i] = p
    return f


def update(value, table, seen, cost, multiple):
    while value > 1:
        p = table[value] or value
        value //= p
        exponent = 1
        while value % p == 0:
            exponent += 1
            value //= p
        if exponent <= seen[p]:
            continue
        logp = arb(p).log()
        if seen[p] == 0:
            cost += logp
        multiple += logp*(exponent-seen[p])
        seen[p] = exponent
    return cost, multiple


def thresholded(b, U, table, expected):
    size = len(U)
    lam = sum(Fraction(b, j) for j in U)/size
    rate = arb(lam.numerator)/lam.denominator
    L, H = arb(SMALL.numerator)/SMALL.denominator, arb(LARGE)
    seen = [bytearray(b*STOP+1) for _ in U]
    cost, multiple = [arb(0)] * size, [arb(0)] * size
    events = [bytearray(STOP+1) for _ in range(4)]
    # Row indices 0,1 are ordinary races and 2,3 also impose the two deviations.
    for m in range(1, STOP+1):
        for i, r in enumerate(U):
            term = r+(m-1)*b
            cost[i], multiple[i] = update(term, table, seen[i], cost[i], multiple[i])
            if m in (START, 233, 997):
                segment = range(r, term+1, b)
                lval = lcm(*segment)
                rad = prod(p for p, k in enumerate(seen[i]) if k)
                require(arb(lval).log().overlaps(multiple[i]), ("lcm", b, r, m))
                require(arb(rad).log().overlaps(cost[i]), ("radical", b, r, m))
        if m < START:
            continue
        order = sorted(range(size), key=cost.__getitem__)
        for a, c in zip(order, order[1:]):
            require(cost[a] < cost[c], ("order", b, m))
        center = rate*m
        scale = arb(m).sqrt()
        small, large = L*scale, H*scale
        for case in (0, 1):
            i, j = (order[0], order[1]) if case == 0 else (order[-1], order[-2])
            events[case][m] = U[i]
            sigma = 1-2*case
            if not lower(small, sigma*(cost[j]-cost[i])):
                continue
            if not all(lower(small, sigma*(center-u[i])) for u in (cost, multiple)):
                continue
            if all(lower(abs(u[k]-center), large) for k in order if k != i
                   for u in (cost, multiple)):
                events[case+2][m] = U[i]
    for i, field in enumerate(("least", "greatest")):
        require([events[i].count(r) for r in U] == expected[field], ("product tally", b, i))
    return events


def segments(events, U):
    # One pass determines the maximal constant segment containing each length.
    powers = {d: Counter() for d in POWERS}
    centers = Counter()
    longest = {r: (0, 0, 0) for r in U}
    ordinary = Counter(events[START:])
    lo = START
    while lo <= STOP:
        r = events[lo]
        hi = lo
        while hi < STOP and events[hi+1] == r:
            hi += 1
        if r:
            if hi-lo+1 > longest[r][0]:
                longest[r] = hi-lo+1, lo, hi
            for m in range(lo, hi+1):
                v = isqrt(m)
                if lo <= m-v and m+v <= hi:
                    centers[r] += 1
            for d in POWERS:
                # Count complete blocks by two integer roots, using only comparisons.
                def root(n):
                    a, b = 0, 2
                    while b**d <= n:
                        a, b = b, 2*b
                    while a+1 < b:
                        m = (a+b)//2
                        if m**d <= n:
                            a = m
                        else:
                            b = m
                    return a
                powers[d][r] += max(0, root(hi+1) - root(lo-1) - 1)
        lo = hi+1

    # Recount without any run information. Each slice includes the left endpoint.
    for d in POWERS:
        direct = Counter()
        j = 1
        while (j+1)**d <= STOP+1:
            a, b = j**d, (j+1)**d
            if START <= a and events[a] and events.count(events[a], a, b) == b-a:
                direct[events[a]] += 1
            j += 1
        require(powers[d] == direct, ("power blocks", d))
    # The prefix array counts adjacent changes. A centered interval is constant
    # exactly when its last and first prefix counts agree.
    changes = array("I", [0])*(STOP+1)
    test = Counter()
    for m in range(START, STOP+1):
        changes[m] = changes[m-1]+(events[m] != events[m-1])
    for m in range(START, STOP+1):
        v = isqrt(m)
        if events[m] and START <= m-v and m+v <= STOP and changes[m+v] == changes[m-v]:
            test[events[m]] += 1
    require(test == centers, "window count")
    return {str(r): {"points": ordinary[r], "centers": centers[r],
                     "longest": list(longest[r]),
                     "blocks": {str(d): powers[d][r] for d in POWERS}} for r in U}


def run():
    ctx.prec = BITS
    ref = json.loads((DIR/"selection.json").read_text(encoding="utf8"))
    require(ref["lengths"] == [START, STOP], "endpoints")
    table = divisors(6*STOP)
    comparison_primes = sieve(6*STOP)
    labels = ("least", "greatest", "least_joint", "greatest_joint")
    data = {}
    for row in ref["races"]:
        b = row["modulus"]
        U = [r for r in range(1, b+1) if gcd(r, b) == 1]
        require(row["residues"] == U, ("units", b))
        test = [bytearray(STOP+1), bytearray(STOP+1)]
        require(races(b, comparison_primes, test) == row, ("comparison", b))
        events = thresholded(b, U, table, row)
        require(events[:2] == test, ("pointwise leaders and trailers", b))
        data[str(b)] = {name: segments(v, U) for name, v in zip(labels, events)}
        print(b, "verified all extremes, runs and block counts")
    return {"lengths": [START, STOP], "bits": BITS, "A": str(SMALL), "B": LARGE,
            "radii": "floor(sqrt(m))", "longest": ["size", "first", "last"],
            "moduli": data}


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--record", action="store_true")
    args = p.parse_args()
    raw = json.dumps(run(), sort_keys=True, indent=2)+"\n"
    if args.record:
        FILE.write_text(raw, encoding="utf8", newline="\n")
    require(FILE.read_text(encoding="utf8") == raw, "record mismatch")
    print("Matched checks/intervals.json")
