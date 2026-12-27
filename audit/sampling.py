"""Finite independent tests for the boundary argument and length sampling.

Integer products use prime valuations and range OR tables. All analytic
comparisons are between rigorous Arb balls. These are checks on examples,
not assertions about locations of zeros or convergence of infinite series.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json

from flint import acb, arb, ctx
from inverse import check, factors, same, units

FILE = Path(__file__).resolve().parents[1] / "checks" / "sampling.json"
BITS = 320
I = acb(0, 1)


def quadrature(func, lo, hi):
    # All uses are entire or meromorphic in the quadrature variable.
    tol = 2.0**-154
    v = acb.integral(lambda x, _: func(x), lo, hi, abs_tol=tol, rel_tol=tol)
    check(v.is_finite(), "finite quadrature")
    return v


def boundary():
    C = Counter()
    # f(n)=1, d=1. Integrate D(u) on the discontinuity intervals
    # [log n, log(n+1)) with a tail at most N^(-1-Re z)/(1+Re z).
    N = 256
    for y in (0, 3, -7, 11):
        z = acb(16, y)
        partial = acb(0)
        for n in range(1, N):
            partial += (n*(acb(n)**(-z-1)-acb(n+1)**(-z-1))/(1+z)
                        -(acb(n)**(-z)-acb(n+1)**(-z))/z)
        G = ((1+z).zeta()-1/z-1)/(1+z)
        check(abs(partial-G) < arb(N)**-17/17, "Laplace normalization")
        C["step_transforms"] += 1
    for v in (-171, -4, -1, 0, 1, 8, 120):
        h = quadrature(lambda t: (1-t)*(I*t*v).exp(), 0, 1)
        same(h.real, arb(v/2).sinc()**2/2, "half tent")
        C["tent_coefficients"] += 1
    # D(u)=exp(-u) for u>0 is the example f(1)=1, f(n)=0 otherwise, d=0.
    # On this example compare the two sides of the limiting Fourier identity
    # directly. Omitted tail in the divided identity is bounded by exp(-L)/2.
    L = 96
    for c, x in ((1, 0), (2, 3), (4, 7), (8, 13), (16, 25)):
        blur = quadrature(lambda u: (-u).exp()*((x-u)*c/2).sinc()**2/2, 0, L)
        spec = quadrature(lambda t: (1-t)*(I*t*(c*x)).exp()/(1+I*c*t), 0, 1)
        check(abs(blur-spec.real) < arb(-L).exp()/2, "boundary swap")
        C["boundary_integrals"] += 1
    return C


def kernel(v, d):
    # Fourier transform of (1+|t|)^(-1-1/d) by the incomplete gamma formula.
    if v.is_zero():
        return arb(2*d)
    eta = arb(1)/d
    z = -I*v
    return 2*(z.exp()*z**eta*z.gamma_upper(-eta)).real


def spectral():
    C = Counter()
    # Independent Laplace mixture of Cauchy densities. Substitution x=u^d
    # removes the fractional power at zero. At x>=2^d the remaining
    # integrand is bounded by exp(-x) before the normalization.
    for d in (8, 16, 64):
        gamma = (1+arb(1)/d).gamma()
        for v in (arb(1)/4096, arb(3)/8, arb(-5), arb(31)):
            f = lambda u: d*(-(u**d)).exp() * (u**(2*d))/(u**(2*d)+v*v)
            h = 2*quadrature(f, 0, 2)/gamma
            tail = 2*arb(-(2**d)).exp()/gamma
            k = kernel(v, d)
            check(abs(h-k) < tail+arb(2)**-121, "Fourier kernel")
            check(0 < k < 2*d, "kernel size")
            C["gamma_vs_mixture"] += 1
            for a in (arb(1)/16, arb(127)/128, arb(257)/256, arb(9)):
                other = kernel(a*v, d)
                check(abs(k-a*other) < abs(1-a)*2*d, "dilation bound")
                check(abs(k-other) < abs(1-a)*4*d, "relative change")
                C["dilations"] += 1
    return C


def packets(N, den, sigma, a):
    """d=64, K=4. Original nodes are separated. The targets coalesce."""
    C = Counter()
    d, K = 64, 4
    limit = N//(den*den)
    e = arb(1)/den
    A, M = arb(N*K)**sigma, 2*d
    cap = 44*K*M*N*N*A*A*e
    X = [i*3//2+3 for i in range(N, 2*N)]
    Y = [(x+limit)//(2*limit+1)*(2*limit+1) for x in X]
    check(len(set(Y)) < N and all(abs(x-y) <= limit for x,y in zip(X,Y)),
          "nonseparated targets")
    c = [I**((3*i*i+i)//2 % 4) for i in range(N)]
    check(all(N <= 2*x and x+1 <= K*N for x in X+Y), "box")
    C["observations"], C["distinct_targets"] = N, len(set(Y))

    @cache
    def gram(i,j):
        if i > j:
            return gram(j,i)
        h = kernel(((i+a)/(j+a)).log(), d) if i != j else arb(M)
        return ((i+a)*(j+a))**sigma*h

    # Compare a pairwise expansion with a single quadratic form after
    # combining coincident frequencies. Check near and far counts row by row.
    expansion = acb(0)
    coalesced = {}
    for i,(x,y) in enumerate(zip(X,Y)):
        coalesced[x] = coalesced.get(x, 0) + c[i]
        coalesced[y] = coalesced.get(y, 0) - c[i]
        near = 0
        for j,(z,w) in enumerate(zip(X,Y)):
            check(abs(x-z) >= abs(i-j), "spacing")
            g = gram(x,z)-gram(y,z)-gram(x,w)+gram(y,w)
            expansion += c[i]*c[j].conjugate()*g
            if den*abs(i-j) <= 2*N:
                near += 1
                check(abs(g) < 4*M*A*A, "near pair")
                C["near_pairs"] += 1
            else:
                check(den*min(abs(x-z),abs(x-w)) >= N, "distance")
                check(abs(g) < (16+8*K)*e*M*A*A, "far pair")
                C["far_pairs"] += 1
        check(near*den <= 5*N, "row count")
    collapsed = sum(u*v.conjugate()*gram(i,j) for i,u in coalesced.items()
                    for j,v in coalesced.items())
    same(collapsed, expansion, "weighted energy")
    check(0 < collapsed.real < cap and collapsed.imag.contains(0), "positive Gram matrix")
    for t in (0, 1, -3, 11, 129, 32768, 2**25):
        s = acb(sigma,t)

        def delta(x):
            return (acb(x+1)**(s+1)-acb(x)**(s+1))/(s+1)

        B = sum(u*delta(x) for x,u in coalesced.items())
        check((1+abs(t))*abs(B) < 12*K*N*N*A, "high frequency")
        tau, H = e.sqrt(), arb(1+abs(t))
        bound = N*A*tau
        check(H**(arb(2)/d)*abs(B) <
              arb(N)**(arb(4)/d)*(12*K*bound + abs(B)**2/bound), "quadratic envelope")
        if abs(t) <= 11:
            # All bases x+u are strictly positive on the path. For complex
            # neighborhoods of the path use analytic logarithms explicitly.
            def field(u, analytic):
                return sum(v*((u+x).log(analytic=analytic)*s).exp()
                           for x,v in coalesced.items())
            val = acb.integral(field, 0, 1, rel_tol=2.**-152, abs_tol=2.**-152)
            same(val, B, "unit smoothing")
            C["unit_integrals"] += 1
        C["split_bounds"] += 1
    C["N"] = N
    return C


def exact_minima(b, end, C):
    """All admissible starts, not just reduced representatives.

    At k=2 the forced primes are the primes of valuation exactly one in
    some term. For every k>=2 this set can only grow. An attaining start
    with radical equal to that lower bound settles all orders at once.
    """
    U = units(b)
    rate_q = sum(Fraction(b,r) for r in U)/len(U)
    rate = arb(rate_q.numerator)/rate_q.denominator
    fp = [()] + [tuple(p for p,e in factors(v).items() if e == 1)
                 for v in range(1, end*end+1)]
    result = {}
    for m in range(4*(b+1), end+1):
        best, rad = None, {}
        for r in U:
            count = Counter()
            cost = 1
            radical = set()
            for x in range(r, r+b*m, b):
                radical.update(factors(x))
                for p in fp[x]:
                    count[p] += 1
                    if count[p] == 1:
                        cost *= p
            rad[r] = prod(radical)
            check(cost == rad[r], "representative radical")
            if best is None or cost < best:
                best = cost
            C["starts"] += 1
            for x in range(r+b*m, m*m+1, b):
                for p in fp[x-b*m]:
                    count[p] -= 1
                    if count[p] == 0:
                        cost //= p
                for p in fp[x]:
                    count[p] += 1
                    if count[p] == 1:
                        cost *= p
                best = min(cost,best)
                C["starts"] += 1
        check(best == min(rad.values()), "exact minimum over every order")
        residual = arb(best).log()-rate*m
        check(residual > 0 or residual < 0, "sign separation")
        key = "positive" if residual > 0 else "negative"
        C[key] += 1
        C["minima"] += 1
        result[m] = (residual,{r: arb(v).log()-rate*m for r,v in rad.items()})
    return result


def scale_test(C, v, n, t, u, p):
    x = arb(n)
    z, y = abs(v)/x**t, abs(v)/x**u
    check(abs(v)*x**(-u-1) < x**(t-u-1) + z**p/x, "low scale")
    C["large_ratio" if z > 1 else "small_ratio"] += 1
    if z < 1:
        check(y**p/x < x**(t-u-1), "high scale")
        C["upper_comparisons"] += 1


def observations():
    C = Counter()
    top = 160
    for b in (1,2,3,4,5,6,7,8,9,10,12):
        values = exact_minima(b, top, C)
        for n,(v,_) in values.items():
            for p in (arb(1), arb(n), arb(1)+arb(n%5)/4):
                scale_test(C, v, n, arb(.5), arb(.75), p)
                scale_test(C, -7*abs(v), n, arb(.625), arb(.875), p)
        for r in range(2,8):
            for j in range(1,14):
                lo, hi = j**r,(j+1)**r
                if lo not in values or hi > top+1:
                    continue
                check(hi-lo <= r*(2*j)**(r-1), "count bound")
                for s in (lo, (lo+hi)//2, hi-1):
                    vs, row = values[s]
                    loss = max(-vs,arb(0))
                    block = arb(0)
                    for n in range(lo,hi):
                        v, other = values[n]
                        # Direct change of the minimum and sum over candidates.
                        # For a single candidate the upper bound is an equality.
                        if s != n:
                            change = [abs(row[r0]-other[r0]) for r0 in row]
                            if len(row) == 1:
                                same(abs(v-vs), change[0], "one class")
                            else:
                                check(abs(v-vs) < sum(change), "class variation")
                            C["changes"] += 1
                        block += loss*arb(n)**(-1-arb(.625))
                    if loss > 0:
                        check(block < r*2**(r-1)*loss*arb(j)**(-1-r*arb(.625)),
                              "compressed moment")
                    C["block_choices"] += 1
    # Independent tests of large powers using exact integer inequalities.
    for r in range(1,65):
        for j in (1, 2, 31, 257, 4099, 10**20+7):
            lo,hi = j**r,(j+1)**r
            size = hi-lo
            check(size <= r*(2*j)**(r-1), "wide block")
            check((size-1)**r <= (r*2**(r-1))**r * lo**(r-1), "displacement")
            C["integer_widths"] += 1
    C["max_length"] = top
    return C


def run():
    ctx.prec = BITS
    ctx.threads = 1
    return {"precision_bits": BITS, "boundary": boundary(), "kernel": spectral(),
            "packets": [packets(36,6,arb(.75),arb(0)),
                        packets(48,4,arb(1.125),arb(.375))],
            "sampling": observations()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    raw = json.dumps(run(), indent=2, sort_keys=True)+"\n"
    if args.record:
        FILE.write_text(raw, encoding="utf8", newline="\n")
    check(FILE.read_text(encoding="utf8") == raw, "report mismatch")
    print("Matched checks/sampling.json")
