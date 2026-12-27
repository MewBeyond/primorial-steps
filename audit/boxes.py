"""Exact checks of interpolation, fixed divisors and the two ordinary box tests."""

from argparse import ArgumentParser
from math import gcd, factorial, lcm, prod
from random import Random

from flint import ctx, fmpz_mat, fmpz_mpoly_ctx
from gmpy2 import iroot, isqrt, mpz
from spacing import check, compare


def identity():
    ring = fmpz_mpoly_ctx.get(("x", "p", "q", "a", "b", "i", "j", "k"), "lex")
    x, p, q, a, b, i, j, k = ring.gens()
    y, z = x+p, x+p+q
    coefficient = p*q*(p+q)*(x*y+x*z+y*z)
    check(q*y**2*z**2+p*x**2*y**2 == (p+q)*x**2*z**2+coefficient, "bend")
    # Clear denominators in the interpolation remainder.
    remainder = (q*(a+i*b)*y**2*z**2+p*(a+k*b)*x**2*y**2
                 -(p+q)*(a+j*b)*x**2*z**2)
    other = b*(q*i*y**2*z**2+p*k*x**2*y**2-(p+q)*j*x**2*z**2)
    check(remainder == a*coefficient+other, "weighted bend")
    return {"bend_terms": len(coefficient.coeffs()), "weighted_terms": len(remainder.coeffs())}


def row(u, t, width, translate=0, stop=4):
    return [u**i for i in range(4)] + [
        u**i*(t-(translate if i < stop else 0)) for i in range(width-4)]


def shifts():
    rng = Random(1045)
    count, loss = 0, None
    for b in (1, 8, 12, 49, 72, 128, 729, 101, 107, 303, 997, 10501):
        for _ in range(15):
            x, a = rng.randrange(500), 1+6*b
            us = rng.sample([u for u in range(-75, 76) if gcd(x+u, b) == 1], 10)
            ts = [(a*pow((x+u)**2, -1, b)) % b+b*rng.randrange(-5, 6) for u in us]
            T = ts[0]
            U, V, W = max(map(abs, us)), max(abs(t-T) for t in ts), max(map(abs, ts))
            for n, e in ((8, 2), (10, 4)):
                def det(c, stop=4):
                    return int(fmpz_mat([row(u, t, n, c, stop)
                                        for u, t in zip(us[:n], ts[:n])]).det())
                d = det(0)
                check(d == det(T) and d % (b**e) == 0, "mixed shift")
                check(abs(d) <= factorial(n)*U**(12 if n == 8 else 21)
                      * V**4 * W**(n-8), "mixed bound")
                count += 1
                if n == 10 and d and loss is None and det(T, 6) % b**4:
                    loss = {"b": b, "a": a, "X": x, "u": us, "t": ts, "T": T,
                            "det": d, "fully_translated": det(T, 6)}
    check(loss is not None, "need a counterexample to full translation")
    return {"checked": count, "failure_if_all_six_shifted": loss}


def published_example():
    us = [25, 12, 60, 117, 32, 1, 124, 41, 112, 0]
    ts = [36, 149, 407, 184, 120, 352, 72, 200, 403, 137]
    check(all((228+u)**2*t % 49 == 1 for u, t in zip(us, ts)), "rows mod 49")
    def det(stop):
        return int(fmpz_mat([row(u, t, 10, 36, stop) for u, t in zip(us, ts)]).det())
    d, mixed, full = [det(k) for k in (0, 4, 6)]
    check(d == mixed and d % 7**10 == 0 and d % 7**11, "valuation ten")
    check(full % 7**7 == 0 and full % 7**8 == 2470629, "valuation seven")
    return {"raw": d, "mixed": mixed, "all_shifted": full,
            "u": us, "t": ts, "X": 228, "T": 36, "a": 1, "b": 49}


def cofactors(rows):
    n = len(rows)
    return [(-1)**(n-k)*int(fmpz_mat([r[:k]+r[k+1:] for r in rows]).det())
            for k in range(n+1)]


def fixed():
    out = []
    for degree in range(1, 6):
        n = 4+degree
        us = list(range(1, 21))
        values = [u**degree+u+1 for u in us]
        L = lcm(*values)
        rows = [row(u, L//v, n+1) for u, v in zip(us, values)]
        c = cofactors(rows[:n])
        check(c[-1] != 0 and all(sum(a*b for a, b in zip(c, r)) == 0
                                 for r in rows), "nontrivial relation")
        v = [sum(a*u**i for i, a in enumerate(c[4:])) for u in us]
        D = c[-1]**2*prod(v[:n])
        check(D and all(d and D % d == 0 for d in v), "fixed divisor")
        out.append({"degree": degree, "bits": abs(D).bit_length(),
                    "nonpivot_rows": len(rows)-n})
    rows = [row(u, u**2+(u == 1), 6) for u in range(1, 21)]
    c = cofactors(rows[:5])
    check(c[-1] and c[-2]+c[-1] == 0, "exceptional point")
    check(fmpz_mat(rows).rank() == 5 and fmpz_mat(rows[1:]).rank() == 4,
          "rank after deleting the zero denominator")
    return {"certificates": out, "singular_pivot": c}


def clusters():
    examples, crowded, sharp = 0, 0, set()
    moduli = (((2, 7),), ((3, 5),), ((5, 4),), ((7, 3),),
              ((2, 4), (3, 3)), ((2, 3), (5, 2)), ((11, 1), (13, 1)))
    for factors in moduli:
        b = prod(p**e for p, e in factors)
        for D in (1, 3, b, -2*b):
            for n in range(1, 6):
                roots = [i for i in range(1, b+1) if gcd(i, b) == 1][:n]
                for poly in (lambda x: D*prod(x-r for r in roots),
                             lambda x: x**n-D, lambda x: D*(x-1)**n):
                    check(poly(0) % D == 0 and gcd(poly(0)//D, b) == 1, "unit")
                    sols = [x for x in range(-abs(D)*b//2, -abs(D)*b//2+b)
                            if poly(x) % (D*b) == 0]
                    for p, e in factors:
                        labels = {x % p**((e+n-1)//n) for x in sols}
                        check(len(labels) <= n, "prime power labels")
                        crowded += len(sols) > n
                        examples += 1
                        if len(labels) == n:
                            sharp.add(n)
    check(crowded > 0 and len(sharp) == 5, "coverage of degrees")
    return {"tested": examples, "more_solutions_than_degree": crowded,
            "degrees_attaining_label_bound": sorted(sharp)}

def margins():
    N = mpz(factorial(10))
    counts = [0]*4
    for power in (500, 531, 1021):
        m = N**power
        limit = iroot(m**43//N**500, 13)[0]
        check(N**500*limit**13 <= m**43 < N**500*(limit+1)**13, "last height")
        for H in (mpz(1), m**3//N**5, m**3, limit):
            B = isqrt(N**5*H//m**3)+1
            check(N**100*B**13 <= m**2 and N**5*H <= m**3*B**2, "envelope")
            for P in {mpz(1), isqrt(B), B}:
                U = P*N**2
                W = m*B**2//P**2
                low, mid, high = U**3, N**23*P**2*B**4, m*B**2
                check(low < mid < high, "threshold order")
                for b in [mpz(1), low-1, low, low+1, mid-1, mid, mid+1,
                          high-1, high, high+1, m**4]:
                    V = (N**2*b+2*m*N**4*B**2)//(m*P**2)
                    if b >= high:
                        check(U**5 < b and factorial(10)*U**21*V**4*W**2 < b**4,
                              "ten columns")
                        counts[0] += 1
                    elif b > mid:
                        check(U**5 < b and factorial(8)*U**12*V**4 < b**2,
                              "eight columns")
                        counts[1] += 1
                    else:
                        if b > low:
                            Z = U
                            counts[2] += 1
                        else:
                            K = (isqrt(b)+1)*N**2
                            check(2*b*N**3 < K**2 <= N**11*P**3, "grain")
                            Z = P*K*N
                            counts[3] += 1
                        check(Z*N <= m*P and 24*H*Z**3*N**4 <= (m*P)**4
                              and 32*m*b*Z*N**2 <= (m*P)**2, "tight window")
    return dict(zip(("ten", "eight", "line", "two_ends"), counts))


def run():
    ctx.threads = 1
    return {"identity": identity(), "shifts": shifts(), "positive_example": published_example(),
            "divisors": fixed(),
            "interpolation": clusters(), "rounding": margins()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "boxes.json")
