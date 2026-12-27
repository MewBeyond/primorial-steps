"""Independent finite tests for the one-sided minimum criterion.

The integer checks use direct valuations and products. Analytic probes use
complex balls with exact dyadic input, or ratios formed inside Arb. These
tests concern finite instances only. The quantified claims are in Lean.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
import json

from flint import (acb, acb_series, arb, ctx, dirichlet_char, dirichlet_group,
                   fmpq_mpoly_ctx, fmpz_poly)

FILE = Path(__file__).resolve().parents[1] / "checks" / "inverse.json"
PRECISION = 320


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def same(a, b, reason):
    err = acb(a - b)
    check(err.contains(0) and err.abs_upper() < arb(2)**-105, reason)


@cache
def factors(n):
    p, a = 2, {}
    while p*p <= n:
        while n % p == 0:
            a[p] = a.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        a[n] = 1
    return a


@cache
def units(q):
    return tuple(i for i in range(1, q+1) if gcd(i, q) == 1)


@cache
def force(n, k):
    return tuple(p for p, e in factors(n).items() if e < k)


@cache
def base(n):
    f = factors(n)
    return next(iter(f)) if len(f) == 1 else 1


@cache
def vm(n):
    return arb(base(n)).log()


def class_products(b, n):
    # exp of every uncentered class sum, and the full envelope before centering.
    v = dict.fromkeys(units(b), 1)
    whole = 1
    for j in v:
        whole *= lcm(*range(1, n//j+1))
        for i in range(1, n//j+1):
            r = (i*j-1) % b + 1
            if r in v:
                v[r] *= base(i)
    return v, whole


def integer_checks():
    counts, samples = Counter(), []
    for b in range(1, 9):
        U = units(b)
        rate = sum(arb(b)/j for j in U) / len(U)
        for m in range(4, 4*(b+1)+4):
            cap = m*m - (m-1)*b
            starts = [a for a in range(1, cap+1) if gcd(a, b) == 1]
            if not starts:
                counts["empty"] += 1
                continue
            for k in sorted({2, 5, 2+((b+2*m) % 5)}):
                # A multiplier prime has valuation at least k, as two
                # consecutive coprime reduced terms cannot both contain it.
                best = None
                for a in starts:
                    pool = set()
                    for i in range(m):
                        pool.update(force(a+i*b, k))
                    d = b*prod(pool)**k
                    if best is None or d < best:
                        best, start, least = d, a, prod(pool)
                counts["candidate_progressions"] += len(starts)
                counts["minima"] += 1
                check(best == b*least**k, "normalized step")
                check(gcd(start*least**k, best) == least**k, "reduced step")
                for i in range(m):
                    for p, e in factors(start+i*b).items():
                        check(e >= k or least % p == 0, "missed valuation")
                # A dense search through admissible multipliers for tiny cases.
                if m <= 6 and least**k <= 10000:
                    for a in starts:
                        for g in range(1, least**k):
                            if all(not force(g*(a+i*b), k) for i in range(m)):
                                raise ArithmeticError("smaller multiplier")
                        counts["dense_multipliers"] += least**k-1
                if m < 4*(b+1):
                    continue
                costs = {}
                for r in U:
                    radical = prod(set().union(*(factors(r+i*b) for i in range(m))))
                    direct = set()
                    for j in U:
                        for p in range(2, b*m//j+1):
                            if (j*p-r) % b == 0 and factors(p) == {p: 1}:
                                direct.add(p)
                    costs[r] = prod(direct)
                    check(costs[r] == radical, "representative prime cut")
                    check(best <= b*radical**k, "representative construction")
                gap = arb(least).log() - rate*m
                check(not gap.contains(0), "ambiguous sign")
                loss = -gap if gap < 0 else arb(0)
                for t in sorted({0, 1 % b, b-1}):
                    n = b*m+t
                    v, whole = class_products(b, n)
                    check(whole % prod(v.values()) == 0, "class subtotal")
                    check(all(v[r] % costs[r] == 0 for r in U), "coverage of primes")
                    Z = [arb(v[r]).log()-rate*n/b for r in U]
                    E = arb(whole).log() - rate*n*len(U)/b
                    check(all(z > -(rate+loss) for z in Z), "class lower bound")
                    check(sum(abs(z) for z in Z) < E+2*len(U)*(rate+loss), "two-sided sum")
                    counts["class_inequalities"] += len(U)
                if m == 4*(b+1) and k == 2:
                    samples.append([b, m, start, str(least), str(best)])
    return {"counts": dict(counts), "rows_b_m_start_base_step": samples}


def leading(c, q, z):
    # Determine the first surviving moment in the cyclotomic quotient.
    order = dirichlet_group(q).exponent()
    cyclotomic = fmpz_poly.cyclotomic(order)
    exps = {i: c.chi_exponent(i) for i in units(q)}
    root = acb(0, 2*arb.pi()/order).exp()
    for i, power in exps.items():
        same(c(i), root**power, "root of unity encoding")
    for d in range(q):
        polynomial = [0]*order
        for i, power in exps.items():
            polynomial[power] += i**d
        first = fmpz_poly(polynomial) % cyclotomic
        if first:
            L = sum(c(i)*i**d for i in units(q))
            check(not L.contains(0), "zero leading coefficient")
            return d, L*prod(-z-i for i in range(d))/factorial(d)
    raise ArithmeticError("singular moment matrix")


def radial(c, q, z, d, leading_term, n):
    w = 1-z-d
    scale = leading_term/(q*w)
    delta = sum(c(j)*acb(n*q+j)**(-z) for j in range(1, q+1))
    a, b = acb(n*q)**w, acb((n+1)*q)**w
    error = delta-scale*(b-a)
    change = abs(abs(a)-abs(b))
    check(change > 0 and 2*abs(error) < abs(scale)*change, "radial inequality")


def periods():
    counts = Counter()
    tests = [acb(.625, .25), acb(.75, 12), acb(.875, -3)]
    for q in range(1, 37):
        for lab in units(q):
            c = dirichlet_char(q, lab)
            for s in tests:
                d, f = leading(c, q, s)
                counts[d] += 1
                for n in (2**16+3, 2**19, 2**21+11):
                    radial(c, q, s, d, f, n)
            if q >= 2:
                # A prime support check on two distinct cuts, independent of d.
                for e in (1, 2):
                    b, s = q**e, tests[1]
                    H = sum(c(i)*acb(i)**(-s) for i in units(b))
                    block = sum(c(i)*acb(i)**(-s) for i in range(1, b+1))
                    same(H, block, "period and restricted cut")
    # Arbitrarily high orders are relevant for general periodic sequences.
    for d in range(9):
        q = d+1
        def c(j):
            return (-1)**(j-1)*comb(d, j-1)
        for r in range(d):
            check(sum(c(i)*i**r for i in range(1, q+1)) == 0, "early moment")
        check(sum(c(i)*i**d for i in range(1, q+1)) == (-1)**d*factorial(d), "moment")
        for s in tests:
            radial(c, q, s, d, prod(s+i for i in range(d)), 2**17)
    return {"moments": dict(sorted(counts.items())), "characters": sum(counts.values())//3,
            "character_probes": 3*sum(counts.values()), "binomial_probes": 27}


def lift(c, q, b, s):
    # Compute the lifted L-function in two ways, retaining its derivative.
    var = acb_series([s, 1], 2)
    direct = (-var*arb(b).log()).exp()*sum(
        c(i)*var.zeta(arb(i)/b) for i in units(b))
    induced = var.dirichlet_l(c)
    for p in factors(b):
        if q % p:
            pe = (-var*arb(p).log()).exp()
            check(not (1-c(p)*pe[0]).contains(0), "Euler factor")
            induced *= 1-c(p)*pe
    for k in (0, 1):
        same(direct[k], induced[k], "Euler product and Hurwitz sums")
    return -direct[1]/direct[0]


def projection():
    counts = Counter()
    cut = 61
    z = acb(.625, 1.25)
    R = acb(3.5, 5)
    for q in range(1, 10):
        for b in sorted({q, q*q, q*6}):
            U = units(b)
            rate = sum(arb(1)/j for j in U)/len(U)
            classes = [class_products(b, n)[0] for n in range(1, cut+1)]
            for lab in units(q):
                c = dirichlet_char(q, lab)
                mu = sum(c(j) for j in U)*rate
                seq = [acb(0)]
                partial = [acb(0)]
                for n in range(1, cut+1):
                    v = vm(n)*c(n) if gcd(n, b) == 1 else acb(0)
                    partial.append(partial[-1]+v)
                    coeff = sum(c(j)*arb(classes[n-1][j]).log() for j in U)
                    same(coeff, sum(c(j)*partial[n//j] for j in U), "projected subtotal")
                    counts["class_projections"] += 1
                    seq.append(coeff-mu*n)
                for s in (z, R):
                    power = [acb(0)]+[acb(n)**(-s) for n in range(1, cut+2)]
                    direct = sum(seq[n]*(power[n]-power[n+1]) for n in range(1, cut+1))
                    factored = acb(0)
                    for j in U:
                        if j <= cut:
                            factored += c(j)*power[j]*sum(
                                c(i)*vm(i)*power[i] for i in range(1, cut//j+1) if gcd(i, b) == 1)
                    factored -= mu*sum(power[1:cut+1])+seq[cut]*power[-1]
                    same(direct, factored, "boundary term in Abel transformation")
                    counts["abel"] += 1
                    quotient = lift(c, q, b, s)
                    counts["level_changes"] += 1
                    if s == R:
                        last = 2048
                        test = sum(vm(i)*c(i)*acb(i)**(-s) for i in range(2, last+1)
                                   if base(i) > 1 and gcd(i, b) == 1)
                        r = s.real-1
                        tail = arb(last)**(-r)*(arb(last).log()/r+1/r**2)
                        check(abs(test-quotient) < tail, "Dirichlet logarithmic derivative")
                        counts["log_derivatives"] += 1
    return dict(counts)


def disk_tests():
    # The analytic continuation on the open disk is a theorem, not a grid inference.
    counts = Counter()
    N = 128
    for a in range(5, 16):
        for b in range(-5, 6):
            if (a-10)**2+b*b >= 36:
                continue
            z = acb(a/8, b/8)
            r = z.real
            counts["disk"] += 1
            if z == 1:
                continue
            eta = 1-sum(acb(2*i)**(-z)-acb(2*i+1)**(-z) for i in range(1, N+1))
            bound = abs(z)*arb(2)**(-1-r)*arb(N)**(-r)/r
            closed = (1-2*acb(2)**(-z))*z.zeta()
            check(abs(closed-eta) < bound and abs(closed-1) < 1, "alternating disk")
            Z = z.zeta()*(z-1)
            cells = 1+sum((z-1)*acb(i)**(-z)+acb(i+1)**(1-z)-acb(i)**(1-z)
                          for i in range(1, N+1))
            check(abs(cells-Z) < 2*abs(z-1)*abs(z)/arb(N).sqrt(), "regularization")
            counts["alternating"] += 1
            for n in (1, 2, 5, 19, 123, 8191):
                error = acb(n)**(-z)-acb(n+1)**(-z)-z*acb(n)**(-z-1)
                check(abs(error) < 6*arb(n)**arb(-2.5), "second-order kernel")
                counts["remainders"] += 1
    return dict(counts)


def contours():
    # Direct interval quadrature truncated at +/-T. The tails use the
    # absolute bounds 1/t^2 and 1/|t|^3 on the rational denominators.
    T = 512
    tol = 2.0**-66

    def integrate(f):
        return acb.integral(f, -T, T, rel_tol=tol, abs_tol=tol)/(2*arb.pi())

    for a, b in ((1, 3), (3, 4), (1, 1), (7, 6), (2, 1), (3, 1)):
        x = arb(a)/b
        lx = x.log()
        for sigma in (arb(.75), arb(3)):
            def weight(t, analytic):
                s = sigma+acb(0, 1)*t
                return (s*lx).exp()/(s*(s+1))
            ideal = 1-1/x if a > b else 0
            tail = x**sigma/(arb.pi()*T)
            check(abs(integrate(weight)-ideal) < tail, "ramp inversion")
    for N in (1, 2, 4, 7):
        lx = arb(N).log()
        def pole(t, analytic):
            s = 3+acb(0, 1)*t
            return ((s+1)*lx).exp()/((s-1)*s*(s+1))
        tail = arb(N)**4/(2*arb.pi()*T**2)
        check(abs(integrate(pole)-arb(N-1)**2/2) < tail, "pole integral")
    count = 0
    for t in (0, 1, 4, -17, 31, -2048, 16384):
        H = 1+abs(t)
        for alpha in (.625, .75, .875, 1):
            s = acb(alpha, t)
            for n in (1, 9, 111, 2000, 32769):
                diff = abs((acb(n+1)**(s+1)-acb(n)**(s+1))/(s*(s+1)))
                check(diff < 6*arb(n)**alpha/H, "low frequency")
                check(diff < 45*arb(n)**(1+alpha)/(H*H), "high frequency")
                for e in (.015625, .0625, .5, 1):
                    check(diff < 45*arb(n)**(alpha+e)*arb(H)**(-1-e), "interpolation")
                    count += 1
    return {"quadrature_cut": T, "inversions": 12, "pole_cases": 4, "differences": count}


def symbolic():
    x, s, j, a, c, d, h, r, m = fmpq_mpoly_ctx.get(
        ("x", "s", "j", "a", "C", "D", "H", "R", "M")).gens()
    # Formal numerators after clearing the displayed denominators.
    tests = {
        "elimination": (-s*j)*(1+a*x)+s*a*(1+j*x)-s*(a-j),
        "pole_split": 2-((s+1)-(s-1)),
        "endpoint": (x**2-(x-1)**2)-(2*x-1),
        "centered_quotient": -h*((s-1)*d+c)+c*(h-r*(s-1)*c)
                             - (s-1)*(-h*d-r*c**2),
        "mobius_gap": (2*m-a)**2+j**2-(a*a+j*j)-4*m*(m-a),
        "disk_geometry": 25*a*a-16*(a*a+j*j)-(5*a-4)**2
                  + ((4*a-5)**2+16*j*j-9)
    }
    for name, poly in tests.items():
        check(not poly, name)
    return sorted(tests)


def run():
    ctx.prec = PRECISION
    ctx.threads = 1
    return {"precision_bits": PRECISION, "symbolic": symbolic(), "arithmetic": integer_checks(),
            "periods": periods(), "characters": projection(), "disk": disk_tests(),
            "kernel": contours()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    raw = json.dumps(run(), indent=2, sort_keys=True)+"\n"
    if args.record:
        FILE.write_text(raw, encoding="utf8", newline="\n")
    check(FILE.read_text(encoding="utf8") == raw, "report mismatch")
    print("Matched checks/inverse.json")
