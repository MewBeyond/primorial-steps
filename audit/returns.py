"""Independent prefix searches, overlap counts and rectangle tests.

The small boxes are finite experiments. The large Y tests exercise the
explicit prime and endpoint inequalities, without assuming a threshold
for equidistribution or enumerating an exponential rectangle.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

from flint import arb, ctx
from free import sieve
from spacing import check, compare


def primes(B):
    tab = bytearray(b"\1")*(B+1)
    for p in range(2, isqrt(B)+1):
        if tab[p]:
            tab[p*p::p] = bytes((B-p*p)//p+1)
    return [n for n in range(2, B+1) if tab[n]]


def packed(free, X):
    # Bit zero represents the integer one.
    data = bytearray((X+7)//8)
    for j, v in enumerate(free[1:X+1]):
        data[j//8] |= v << (j % 8)
    return int.from_bytes(data, "little")


def scan(X, stop, free):
    bits = packed(free, X+stop)
    mask = (1 << X)-1
    initial = bits & mask
    best = [(X+1, 0), (X+1, 0)]
    for t in range(1, stop+1):
        bits >>= 1
        changed = initial ^ (bits & mask)
        ev = (initial & changed).bit_count(), changed.bit_count()
        for i in range(2):
            if ev[i] < best[i][0]:
                best[i] = ev[i], t
    # Confirm the two witnesses directly.
    for i, (value, t) in enumerate(best):
        check(value == sum(free[n] != free[n+t] and (i or free[n])
                           for n in range(1, X+1)), "prefix bit order")
    return {"X": X, "shifts_through": stop, "min_forward_and_t": list(best[0]),
            "min_Hamming_and_t": list(best[1])}


def overlaps(free, ps):
    count, high, hits = 0, 0, 0
    for X, Y in ((1000, 3), (31001, 7), (117649, 11)):
        for s in (1, 2, 6, 13):
            for t in (1, 12, 900, 44100, 201601):
                failed = {n for n in range(1, X+1) if free[n] and not free[t+s*n]}
                sets = []
                for p in ps:
                    if p > 48*Y:
                        break
                    if p <= Y or t*s*s % (p*p) == 0:
                        continue
                    a = (-t*pow(s, -1, p*p)) % (p*p)
                    check(a and gcd(s, p) == 1, "nonzero residue")
                    S = {n for n in range(a, X+1, p*p) if free[n]}
                    check(S <= failed, "one-sided implication")
                    sets.append(S)
                total = sum(map(len, sets))
                pair = [len(S & T) for S, T in combinations(sets, 2)]
                k = len(sets)
                check(max(pair) <= X//Y**4+1, "overlap price")
                check(total**2 <= len(failed)*(total+2*sum(pair)), "second moment")
                check(2*sum(pair)*Y**4 <= k*k*(X+Y**4), "incidences")
                count += 1
                high = max(high, max(pair))
                hits += total
    return {"cases": count, "incidences": hits, "max_pair": high}


def rectangle(X, Y, J, ps, free):
    stride = prod(p for p in ps if p <= Y)**2
    top = X+stride*J
    check(top < len(free), "sieve size")
    large = [p for p in ps if Y < p <= isqrt(top)]
    original = J*sum(X//(p*p) for p in large)
    bits = packed(free, top)
    mask = (1 << X)-1
    word = bits & mask
    changes, events = [], 0
    for j in range(1, J+1):
        bits >>= stride
        mismatch = (bits & mask) ^ word
        t = stride*j
        changes.append(mismatch.bit_count())
        events += sum((t+X)//(p*p)-t//(p*p) for p in large)
    # Repeat the same mark count by transposing the rectangle.
    columns = 0
    for p in large:
        w = p*p
        step = -pow(stride, -1, w)
        columns += sum((J-1-((n*step-1) % w))//w+1 for n in range(1, X+1))
    check(events == columns and sum(changes) <= events+original, "transpose")
    tail = sum(F(1, p*p) for p in large)
    check(events <= X*J*tail+min(J, X)*len(large), "long side")
    return {"X": X, "Y": Y, "J": J, "stride": stride,
            "total_changes": sum(changes), "total_marks": events+original,
            "minimum": min(changes), "minimizing_j": changes.index(min(changes))+1}

def bands(Y, ps):
    check(Y >= 512 and ps[-1] > 48*Y, "prime list")
    base = prod(p for p in ps if p <= Y)
    band = [p for p in ps if Y < p <= 48*Y]
    limit = 4**(6*Y)
    # Cover as many primes as possible under the product constraint.
    cost, count = 1, 0
    for p in band:
        if cost*p*p > limit:
            break
        cost *= p*p
        count += 1
    left = len(band)-count
    check(4**Y < (48*Y)**left and 4*left*arb(Y).log() > Y, "band")
    J = 4**(4*Y)
    check(base*base*J <= limit, "stride")
    for X in (1, Y**3, J-1, J, J+1, J**2):
        check(isqrt(X+base*base*J)*4**Y <= 2*max(X, J), "endpoint")
    # Include an upper bound for the entire omitted tail by comparison
    # with the series over all integers beyond the explicit prime list.
    bound = sum(1/arb(p*p) for p in ps if p > Y)+1/arb(ps[-1])
    check(bound*Y*arb(Y).log() < 12, "prime reciprocal squares")
    return {"Y": Y, "primes": len(band), "max_covered": count, "min_left": left}


def run():
    ctx.threads, ctx.prec = 1, 160
    level = F(145003, 195004)
    c = F(29, 78)
    check(c < level/2 and min(1-c, 2-4*c) == F(20, 39), "strict exponents")
    check(F(4, 11) < c and 2-4*F(4, 11) == F(6, 11), "earlier endpoint")
    check(2*48**2 == 4608 and 8*4608 == 36864 and 2*4608**2 == 42467328
          and 4*4608**2 == 84934656, "constants")
    ps = primes(250000)
    free = sieve(2**23)
    return {"interior_example": {"c": str(c), "delta_sup": str(2-4*c)},
            "prefix": [scan(x, 2**17, free) for x in (64, 256, 1024, 8192, 65536)],
            "affine": overlaps(free, ps),
            "toy_rectangles": [rectangle(x, y, j, ps, free) for x, y, j in (
                (65, 3, 1024), (4096, 3, 513), (129, 5, 2048),
                (8192, 5, 512), (32, 7, 128), (8192, 7, 128))],
            "bands": [bands(y, ps) for y in (512, 521, 1024, 4096)]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "returns.json")
