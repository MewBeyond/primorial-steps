"""Independent checks of squarefree counts, densities, and lcm divisibility.

The direct progression count uses a bit sieve, the quotient count uses
square divisors, and the correction uses independent progressions modulo
e*d^2. We do not instantiate a non-effective asymptotic threshold.
"""

from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

from flint import arb, ctx
from spacing import check, compare


def sieve(n):
    free = bytearray(b"\1")*(n+1)
    free[0] = 0
    for d in range(2, isqrt(n)+1):
        free[d*d::d*d] = bytes(n//(d*d))
    return free


@lru_cache(maxsize=40000)
def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0)+1
            n //= d
        d += 1
    if n > 1:
        out[n] = 1
    return out


def mu(n):
    factors = factor(n)
    return 0 if any(e > 1 for e in factors.values()) else (-1)**len(factors)


def divisors(n):
    out = [1]
    for p, e in factor(n).items():
        out = [v*p**j for v in out for j in range(e+1)]
    return sorted(out)


def density(q):
    a = 6/arb.pi()**2
    for p in factor(q):
        a *= arb(p**2)/(p**2-1)
    return a


def scale(f):
    return arb(f.numerator)/f.denominator


def modular(m, a, b, h):
    if gcd(b, h) > 1:
        return 0
    j = (-a*pow(b, -1, h)) % h
    return (m-1-j)//h+1


def progression(m, a, b, g, R, free):
    check(gcd(a, b) == 1 and mu(g), "inputs")
    H = a+(m-1)*b
    terms = range(a, H+1, b)
    exact = sum(free[g*n] for n in terms)
    corr = prod((F(p-1, p) for p in factor(g) if b % p), start=F(1))
    check(corr == sum(F(mu(e), e) for e in divisors(g) if gcd(e, b) == 1),
          "correction")
    tau = len(divisors(g))
    check(corr*tau >= 1, "loss from common factor")
    count, cut, mass = 0, 0, F(0)
    for d in range(1, max(isqrt(H), R)+1):
        if gcd(g, d) > 1 or not mu(d):
            continue
        value = mu(d)*sum(mu(e)*modular(m, a, b, d*d*e) for e in divisors(g))
        count += value
        if d <= R:
            cut += value
            if gcd(b, d) == 1:
                mass += F(mu(d), d*d)
    check(count == exact, "complete square-divisor expansion")
    # A second truncation uses valuations of the progression terms.
    direct, tail, price = 0, set(), 1
    for n in terms:
        f = factor(n)
        root = prod(p**(e//2) for p, e in f.items())
        price = max(price, prod(e+1 for e in f.values()))
        if root > R:
            tail.add(n)
        if gcd(n, g) == 1:
            direct += sum(mu(d) for d in divisors(root) if d <= R)
    check(cut == direct, "truncation and CRT")
    check(abs(cut-m*mass*corr) <= R*tau, "rounding")
    check(abs(count-cut) <= len(tail)*price, "large roots")
    den = density(b*g)
    check(abs(den-scale(mass)) < 1/arb(R), "Euler product versus truncated sum")
    main = m*den*scale(corr)
    check(abs(main-count) < len(tail)*price+R*tau+arb(m)/R, "combined bound")
    return (count, cut, len(tail), int((main*10**8).floor().unique_fmpz()))


def carriers():
    tests = hits = 0
    for m, N in ((64, 4), (128, 6), (281, 5), (513, 7), (769, 3)):
        R = m//N
        B = lcm(*range(1, R+1))
        check(B <= 4**R, "small lcm")
        for a, b in ((1, 1), (101, 13), ((R+1)**2, 1), (R**4-m+1, 1),
                     (2**17+1, 191), ((R+3)**2*11, 16)):
            H = a+(m-1)*b
            if H > R**4 or gcd(a, b) > 1:
                continue
            values = range(a, H+1, b)
            L = lcm(*values)
            Z, size = 1, 0
            exponents = {}
            for n in values:
                f = factor(n)
                if prod(p**(e//2) for p, e in f.items()) > R:
                    Z *= n
                    size += 1
                for p, e in f.items():
                    exponents[p] = min(e, exponents.get(p, e))
            hits += size
            C = (size*N+m-1)//m
            for k in (2, 3, 4, 5, 11, 31):
                T = prod(p for p, e in exponents.items() if e < k)
                D = T*B**8*Z
                check(L % T == 0 and D % L == 0, "weight and carrier divisibility")
                check((D//T)**N <= m**((8+4*C)*m), "carrier height")
                tests += 1
    check(hits > 0 and tests > 100, "carrier coverage")
    return {"cases": tests, "large_root_terms_before_k": hits}

def representatives(free):
    X = len(free)-1
    occupied = blocked = 0
    longest = (0, 0, 0)
    for q in range(1, 385):
        for a in range(q):
            g = gcd(a, q)
            j = a or q
            if not mu(g):
                check(not any(free[j::q]), "blocked class")
                blocked += 1
                continue
            while j <= X and not free[j]:
                j += q
            check(j <= X and gcd(j, q) == g, "positive representative in sample")
            longest = max(longest, ((j-1)//q, q, j))
            occupied += 1
    return {"limit_q": 384, "admissible": occupied, "blocked": blocked,
            "largest_failed_prefix_then_q_n": list(longest)}


def all_classes(free):
    # Entire residue vectors, by independent inversion of the square
    # divisibility test on each interval. Include zero and q=1.
    result = []
    for X, q in ((517, 1), (1009, 36), (20011, 625), (50000, 720),
                 (123457, 127**2), (270011, 2**12), (524287, 10007)):
        direct = [0]*q
        inv = [0]*q
        for n in range(1, X+1):
            direct[n % q] += free[n]
        for d in range(1, isqrt(X)+1):
            w = mu(d)
            if w:
                for n in range(d*d, X+1, d*d):
                    inv[n % q] += w
        check(inv == direct, "all residues")
        total, phi, low, high, viable = 0, 0, X, 0, 0
        for a, num in enumerate(direct):
            g = gcd(a, q)
            if not mu(g):
                check(not num, "inadmissible class")
                continue
            viable += 1
            low, high = min(low, num), max(high, num)
            if g == 1:
                total += num
                phi += 1
        centered = max(abs(y*phi-total) for a, y in enumerate(direct) if gcd(a, q) == 1)
        check(total == sum(free[n] for n in range(1, X+1) if gcd(n, q) == 1),
              "center")
        result.append({"X": X, "q": q, "admissible": viable,
                       "min_max_admissible": [low, high],
                       "centered_max_times_phi": centered, "phi": phi})
    return result


def run():
    ctx.threads, ctx.prec = 1, 160
    tests = []
    for m, a, b in ((81, 31, 8), (125, 101, 12), (257, 1, 49),
                    (403, 7771, 30), (1047, 127, 101), (3200, 17, 15),
                    (4157, 1, 1), (16001, 4097, 2)):
        for g in (1, 2, 5, 6, 15, 30, 35, 77):
            if g*(a+(m-1)*b) <= 2**22:
                tests.append((m, a, b, g))
    free = sieve(2**22)
    runs, changed, present = 0, 0, 0
    details = []
    for m, a, b, g in tests:
        for R in (1, isqrt(m), m//5):
            cnt, cut, tail, approx = progression(m, a, b, g, R, free)
            runs += 1
            changed += cnt != cut
            present += tail > 0
            if g in (1, 6, 35) and R == isqrt(m):
                details.append([m, a, b, g, R, cnt, cut, tail, approx])
    return {"truncations": runs, "nonzero_tail_errors": changed,
            "nonempty_large_root_sets": present, "precision": 160,
            "sample_fields": "m a b g R count cut large_roots floor(1e8*main)",
            "sample": details, "carrier": carriers(),
            "representatives": representatives(free), "classes": all_classes(free)}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "free.json")
