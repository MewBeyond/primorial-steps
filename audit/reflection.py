"""Symbolic and rational checks for the reversed blocks and adaptive line estimate."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, prod
from random import Random

from flint import ctx, fmpz_mat, fmpz_mpoly_ctx

from frames import Form, vertices
from spacing import check, compare


def full_sums():
    # Traverse all blocks, not all columns. Count the h-th copy in a
    # column by summing intervals of allowed horizontal exponents.
    r, s = 308751, 390448
    D = A = B = H = J = 0
    for j in range(s+1):
        last = r+2*j
        w = last+1
        D += w
        A += w*last//2
        B += j*w
        H += j*w-j*(j+1)
        J += j*(j-1)+j*(w-2*j)
    g = gcd(A, gcd(B, H))
    check(3*A == 5*B and J == H and 9*r*r+9*r+3*r*s-8*s*s-10*s == 0, "balanced")
    check((A//g, B//g, H//g) == (1455, 873, 599), "degrees")
    check((D, g) == (273001940800, 72413764797200), "rank and scale")
    # Solve for the active height and prime exponent from the two volumes.
    # With p=0, h is log_m(B), q is log_m(Q).
    h = F(325*15+1455, 548*15+1455*4)
    q = (4*h-1)/15
    check(1455*q+548*h == 325 and 15*q == 4*h-1, "contact")
    gamma = 3+2*h
    alpha = (gamma-1)/gamma
    check((gamma, q, alpha) == (F(913, 234), F(94, 1755), F(679, 913)), "exponents")
    check(alpha > F(145003, 195004) > F(29, 39), "fixed subrange")
    return {"d": D, "A": A, "B": B, "h": H, "divisor": g,
            "height": str(gamma), "length": str(1/gamma), "prime_base": str(q),
            "all_moduli": str(alpha), "least": str(1/alpha), "return": str(alpha/2)}


def triangular():
    R = fmpz_mpoly_ctx.get(("u", "t", "X", "a"), "lex")
    u, t, X, a = R.gens()
    f = (X+u)**2*t-a
    count = terms = 0
    for r in range(10):
        for j in range(10):
            for i in range(r+2*j+1):
                for direction in (1, -1):
                    k = min(j, (i if direction == 1 else r+2*j-i)//2)
                    poly = u**(i-(2*k if direction == 1 else 0))*t**(j-k)*f**k
                    leading = (i, j, 0 if direction == 1 else 2*k, 0)
                    c = poly.to_dict()
                    check(c.pop(leading) == 1, "diagonal")
                    for (v, w, _, _), coef in c.items():
                        check(coef != 0 and v <= r+2*w and (w < j or
                              (w == j and direction*(i-v) > 0)), "support")
                    count += 1
                    terms += len(c)
    return {"expansions": count, "off_diagonal_terms": terms}


def exact_dets():
    rng = Random(613913)
    out = []
    # Include origins sharing a prime with b. A modular cancellation
    # of the leading coefficient would give an invalid proof here.
    for r, s, X in ((2, 1, 6), (0, 4, 3), (3, 6, 5), (6, 8, 14), (12, 10, 24)):
        b, a = 24, 5
        cols = [(i, j) for j in range(s+1) for i in range(r+2*j+1)]
        n = len(cols)
        points = []
        good = [i for i in range(1, 2000) if gcd(X+i, b) == 1]
        for u in rng.sample(good, n):
            t = a*pow(X+u, -2, b) % b + b*rng.randrange(1, 80)
            points.append((u, t))
        raw = fmpz_mat([[u**i*t**j for i, j in cols] for u, t in points])
        det = int(raw.det())
        check(det != 0, "rank")
        h = sum(min(j, i//2) for i, j in cols)
        check(det % (b**h) == 0, "modulus")
        power = [min(j, (r+2*j-i)//2) for i, j in cols]
        check(sum(power) == h, "reflected sum")
        reduced = fmpz_mat([[u**i*t**(j-k)*(((X+u)**2*t-a)//b)**k
                             for (i, j), k in zip(cols, power, strict=True)] for u, t in points])
        value = int(reduced.det())
        check(value*b**h == det*X**(2*h), "both changes")
        out.append({"r": r, "s": s, "rows": n, "origin": X, "modulus": b,
                    "h": h, "raw_bits": det.bit_length(), "scaled_bits": value.bit_length()})
    return out



def bounds():
    n, p, z, b, q = [Form(int(i == j) for i in range(6)) for j in range(1, 6)]
    base = [n, 1-50000*n, p, z-p, 211-10000*n-468*z, b, 4-b]
    low = base + [1+p-40*n-b]
    high = base + [40*n+b-1-p, 94+351*p-1755*q, 1755*q+n-94-351*p]
    # Charge one full N for each constant in the three window tests.
    line = vertices(low, [q], {
        "cell": 1-11*n, "curvature": 1+p-2*z-35*n,
        "flatness": 1+p-b-13*n, "slack": 1-2*z-500*n})
    u = p+q+5*n
    w = 1+2*z-2*p
    origin = 1+p-2*n
    v = 1+b
    coarse = 599*(b+2*origin)-n-1455*u-599*v-274*w
    fine = 3*(b+2*origin)+28*q-n-13*u-3*v-2*w
    costs = vertices(high, [], {
        "origin": 1-7*n-q, "sixth": 1-6*q, "scale": q-n,
        "coarse": coarse, "fine": fine, "line": b+3*q-3*u,
        "double_ball": b-8*q-n, "interpolation": 1-2*p-35*n})
    small = vertices(high+[2*z+2*q-b], [], {
        "scale": 2*q-p-20*n, "fourth": b+4*q-4*u})
    # Compare the affine costs on formal exponents, without requiring
    # any of the individual constraints to hold.
    e = 10000*n+468*z-211
    f = 1755*q-94-351*p
    g = -n-f
    check(117*coarse == 238376*n-137*e-97*f, "first volume")
    check(117*fine == 873*n-e-g, "second volume")
    return {"line": line, "high": costs, "small": small}


def factors(k):
    d = 2
    while d*d <= k:
        if k % d == 0:
            j = 0
            while k % d == 0:
                k //= d
                j += 1
            yield d, j
        d += 1 if d == 2 else 2
    if k > 1:
        yield k, 1


def lines():
    # Independently generate lines by a rational slope and then split
    # into primitive residue classes. Use all points and several subsets.
    rng = Random(8528)
    counts = Counter()
    for _ in range(650):
        d = rng.randrange(1, 6)
        x0 = rng.randrange(1, 120)
        u0 = rng.randrange(70, 150)
        s = rng.randrange(-6, 7)
        b = rng.randrange(1, 110)
        classes = defaultdict(list)
        for j in range(74):
            x, u = x0+d*j, u0+s*j
            value = x*x*u
            if u > 0 and gcd(value, b) == 1:
                classes[(value-1) % b+1].append((x, u))
        for a, pts in classes.items():
            if len(pts) < 3:
                continue
            pts = sorted(rng.sample(pts, rng.randint(3, len(pts))))
            m = 1+max((x*x*u-a)//b for x, u in pts)
            (x, u), (z, w) = pts[0], pts[-1]
            h, C = z-x, w-u
            M = h*b//gcd(h*b, abs(C))
            r = max(min(y-x, z-y) for y, _ in pts)
            check(w*r*r <= 2*m*b, "curvature")
            check(abs(C)*x*x <= 2*w*h*z+m*b, "slope")
            for y, v in pts:
                check((y*y*(z*u-x*w+C*y)-h*a) % (h*b) == 0, "cubic")
                check(h*v == z*u-x*w+C*y, "line identity")
            if C == 0:
                counts["horizontal"] += 1
                continue
            counts["increasing" if C > 0 else "decreasing"] += 1
            counts["nonunit"] += int(gcd(h*b, abs(C)) > 1)
            counts["points"] += len(pts)
            fs = list(factors(M))
            check(M == prod(p**e for p, e in fs), "factorization")
            labels = [p**((e+2)//3) for p, e in fs]
            for l in labels:
                check(len({v % l for v, _ in pts}) <= 3, "prime label")
            # Use the smallest number J for which (r/J)^3 < M.
            left, right = 0, r+1
            while left+1 < right:
                mid = (left+right)//2
                if mid**3*M > r**3:
                    right = mid
                else:
                    left = mid
            J = right
            used = set()
            for y, _ in pts:
                idx = (2*y <= x+z, min(y-x, z-y)*J//(r+1),
                       tuple(y % l for l in labels))
                check(idx not in used, "endpoint bins")
                used.add(idx)
            check(len(used) <= 2*J*3**len(fs), "cardinality")
            counts["nontrivial_bins"] += int(J > 1)
    check(min(counts.values()) > 0, "line cases")
    return dict(counts)


def run():
    ctx.threads = 1
    info = {"degrees": full_sums(), "triangular": triangular(),
            "volumes": bounds(), "lines": lines()}
    print("Verified degree sums, support, exponent ranges and slope bounds.")
    info["determinants"] = exact_dets()
    print("Compared the reflected and raw determinants, including nonunit origins.")
    return info


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "reflection.json")
