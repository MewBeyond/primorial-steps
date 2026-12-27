"""Exact local factor checks and independent Hurwitz zeta probes for changing moduli."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod
from pathlib import Path
import json

from flint import acb, arb, ctx, dirichlet_char, dirichlet_group, fmpz_poly
from inverse import check, factors, same, units

FILE = Path(__file__).resolve().parents[1] / "checks" / "moduli.json"
BITS = 384


def costs():
    counts = Counter()
    for b in range(1, 65537):
        f = factors(b)
        R = prod(f)
        L = prod(p-1 for p in f)
        phi = (b//R)*L
        if b <= 2000:
            check(sum(gcd(i, b) == 1 for i in range(1, b+1)) == phi, "unit count")
        check(R**3 <= 16*L**4, "shifted primes")
        M = Fraction(phi*phi, b*R)
        check(M == Fraction(b*L**2, R**3) and 16*M*M*R**3 >= b*b, "two costs")
        if all(e >= 2 for e in f.values()):
            check(256*M**4 >= b, "powerful modulus")
            counts["powerful"] += 1
        counts["total"] += 1
        for q in (1, 2, 3, 4, 6, 11, 30, 60):
            if b % q != 0:
                continue
            S = tuple(p for p in f if q % p)
            X = b//prod(S)
            surcharge = prod(Fraction(p, p-1)**2 for p in S)
            check(X % q == 0 and M*surcharge <= X, "masked cost")
            counts["changes"] += 1
    rows = []
    prev = Fraction(1)
    R, L = 1, 1
    for n in range(1, 513):
        prime = factors(n) == {n: 1}
        if prime:
            R *= n
            L *= n-1
        M = Fraction(factorial(n)*L**2, R**3)
        ratio = Fraction(n-1, n)**2 if prime else Fraction(n)
        check(M == prev*ratio and M*64**n >= factorial(n), "factorial recurrence")
        if n in (5, 6, 7, 8, 10, 11, 12, 20, 30):
            rows.append([n, str(M)])
        prev = M
    return dict(counts), rows


def first_surviving(c, q, Q):
    order = dirichlet_group(q).exponent()
    div = fmpz_poly.cyclotomic(order)
    for d in range(8):
        v = [0]*order
        for j in units(Q):
            v[c.chi_exponent(j % q if q > 1 else 1)] += j**d
        if fmpz_poly(v) % div:
            leading = sum(c(j)*j**d for j in units(Q))
            check(not leading.contains(0), "leading coefficient")
            return d, leading
    raise ArithmeticError("no leading moment in the tested range")


def split(q):
    return next(p for p in range(2, 5000) if (p-1) % q == 0 and factors(p) == {p: 1})


def moment_check():
    hist = Counter()
    for q in range(1, 37):
        Q = q*split(q)
        for lab in units(q):
            c = dirichlet_char(q, lab)
            before, a = first_surviving(c, q, q)
            after, b = first_surviving(c, q, Q)
            check(after != 1 and (before == 0) == (after == 0), "unremoved order one")
            if before == 1:
                check(after >= 2, "order increase")
            hist[f"{before} to {after}"] += 1
            if (q, lab) == (3, 2):
                check(Q == 21 and after == 3, "shifted example")
                same(a, -1, "first moment at 3")
                same(b, -672, "third moment at 21")
    return dict(hist)


def subsets(S):
    for j in range(len(S)+1):
        yield from combinations(S, j)


def test_character(q, lab, s):
    c = dirichlet_char(q, lab)
    p = split(q)
    Q = q*p
    d, leading = first_surviving(c, q, Q)
    w = 1-s-d
    C = leading * prod(-s-j for j in range(d))/(Q*w*factorial(d))
    L = s.dirichlet_l(c)
    A = (1-acb(p)**(-s))*L
    check(not C.contains(0) and d != 1, "coefficient")
    S = [r for r in (5, 7, 11, 13, 17, 19, 23) if Q % r][:3]

    def total_explicit(Y):
        check(Y % q == 0, "period")
        y = Y//q
        tail = sum(c(i)*s.zeta(acb(y)+acb(i)/q) for i in units(q))
        return L-acb(q)**(-s)*tail

    def shifted(Y):
        check(Y % Q == 0, "split period")
        return total_explicit(Y)-acb(p)**(-s)*total_explicit(Y//p)

    def direct(Y):
        return sum(c(j)*acb(j)**(-s) for j in units(Y))

    def sieve(X, primes, probe):
        B = prod(primes)*X
        atom = lambda n: c(n)*acb(n)**(-s)
        main0 = A*prod(1-atom(r) for r in primes)
        main1 = C*acb(X)**w*prod(acb(r)**w-atom(r) for r in primes)
        fee = prod((arb(r)/(r-1))**2 for r in primes)
        partial = acb(0)
        # Sum with signs over all subsets in one step, independently of
        # the prime-by-prime reverse induction in Lean.
        for subset in subsets(primes):
            h = prod(subset)
            partial += (-1)**len(subset)*atom(h)*shifted(B//h)
        if probe:
            res = partial-main0-main1
            check(not partial.contains(0) and not main1.contains(0), "leading terms")
            check(256*abs(res) < fee*abs(main1), "relative test at large X")
        else:
            same(partial, direct(B), "inclusion and exclusion")
        for r in primes:
            u, v = acb(r)**w, atom(r)
            check(abs(u)+abs(v) < (arb(r)/(r-1))**2*abs(u-v), "norm budget")

    sieve(Q, S[:2], False)
    # Ensure no new support in X. Work far from the small-cut transition.
    X = Q
    while X < Q*(1 << 21):
        X *= p
    sieve(X, S, True)
    sieve(X*p, S[1:], True)
    return d


def run():
    ctx.prec = BITS
    ctx.threads = 1
    counts, fact = costs()
    moments = moment_check()
    hist = Counter()
    for q, lab in ((1, 1), (3, 2), (4, 3), (5, 2), (5, 4), (7, 2), (7, 3), (8, 5), (9, 4)):
        for s in (acb(.625, 3), acb(.875, -2)):
            hist[test_character(q, lab, s)] += 1
    return {"precision_bits": BITS, "arithmetic": counts, "factorial_margin": fact,
            "moment_orders": moments, "sieve_probes_by_order": dict(sorted(hist.items()))}

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    raw = json.dumps(run(), indent=2, sort_keys=True)+"\n"
    if args.record:
        FILE.write_text(raw, encoding="utf8", newline="\n")
    check(FILE.read_text(encoding="utf8") == raw, "report mismatch")
    print("Matched checks/moduli.json")
