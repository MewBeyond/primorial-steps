"""Independent checks of the two new frames and of every interval of the scale choice."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, isqrt, prod
from random import Random

from flint import ctx, fmpz_mat, fmpz_mpoly_ctx

from spacing import check, compare


class Form(tuple):
    """Affine functions of log_m(N), log_m(P), log_m(B), log_m(b), log_m(Q)."""

    def __new__(cls, entries):
        return super().__new__(cls, map(F, entries))

    def __add__(self, other):
        if isinstance(other, (int, F)):
            other = (other, 0, 0, 0, 0, 0)
        return Form(a+b for a, b in zip(self, other, strict=True))

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, a):
        return Form(x*a for x in self)

    __rmul__ = __mul__

    def at(self, point):
        return self[0] + sum(a*b for a, b in zip(self[1:], point, strict=True))


def solve(rows):
    """Intersection of five boundary hyperplanes, using rationals throughout."""
    table = [list(row[1:])+[-row[0]] for row in rows]
    for j in range(5):
        k = next((i for i in range(j, 5) if table[i][j]), None)
        if k is None:
            return None
        table[j], table[k] = table[k], table[j]
        row = table[j]
        for i in range(5):
            if i != j and table[i][j]:
                c = table[i][j]/row[j]
                for k in range(j, 6):
                    table[i][k] -= c*row[k]
    return tuple(row[-1]/row[i] for i, row in enumerate(table))


def vertices(conditions, equalities, tests):
    points = set()
    for sub in combinations(conditions, 5-len(equalities)):
        x = solve(equalities + list(sub))
        if x is not None and all(c.at(x) >= 0 for c in conditions):
            check(all(e.at(x) == 0 for e in equalities), "intersection")
            points.add(x)
    check(points and max(x[0] for x in points) == F(1, 50000), "nontrivial region")
    result = {}
    for name, delta in tests.items():
        data = [(delta.at(x), x[0]) for x in points]
        # n = log_m(N) can tend to zero. Prove positive slack for n > 0.
        check(all(d >= 0 and (not n or d > 0) for d, n in data), (name, min(data)))
        result[name] = str(min(d/n for d, n in data if n))
    return {"vertices": len(points), "slack_in_powers_of_N": result}


def exponents():
    # Negative logarithms of the actual cost to budget ratios. Use the
    # original volumes here rather than the cancellations used by Lean.
    n, p, z, b, q = [Form(int(i == j) for i in range(6)) for j in range(1, 6)]
    box = [n, 1-50000*n, p, b, q]
    u = p+q+5*n
    tall = box+[29+n-10*b, 5*n+b-2-2*p, 31+116*p-580*q, 580*q+n-31-116*p]
    v = 2*n+b-1-2*p
    out = {"initial": vertices(tall, [z], {
        "windows": 1-5*n-q, "separation": b+4*q-4*u,
        "prime_scale": q-n, "coarse": 542*b-n-1317*u-790*v,
        "eight": 3*b+28*q-n-13*u-5*v})}
    # Cubic envelope. The coarse determinant is needed only for q > 0.
    original = box+[z-p, 1-500*n-3*z, 4-b]
    sharp = original+[b+20*n-1-p]
    regimes = {"direct": (sharp+[4-3*b], [q]),
               "middle": (sharp+[3*b-4, 53-30*b, q-n,
                                  12*q+4-3*b, 12*n+3*b-4-12*q], []),
               "high": (sharp+[30*b-53, q-n, 1-10*q, 10*q+n-1], [])}
    top = 1+2*z-2*p
    for branch, (region, fixed) in regimes.items():
        # Test each of the two terms used for the absolute vertical width.
        for index, r in enumerate((b, q+1+2*z)):
            side = (b-q-1-2*z) if index == 0 else (q+1+2*z-b)
            if branch == "high" and index == 1:
                # The first term always dominates with positive slack.
                continue
            v = 8*n+r-1-2*p
            margins = {"windows": 1-5*n-q}
            if branch != "direct":
                margins["coarse"] = 266*b-n-741*u-266*v-104*top
            if branch == "high":
                margins.update(vertical=b-q-1-2*z, separation=b+5*q-5*u,
                               ten=4*b+45*q-n-21*u-4*v-2*top)
                cs = region
            else:
                # The tangent factor z0 cancels exactly from both sides.
                j = 14*n+b-1-2*p
                margins.update(tangent=b-2*z-2*q, separation=b+4*q-4*u,
                               six=b+15*q-n-6*u-2*j-v)
                cs = region+[side]
            out[branch+"_"+str(index)] = vertices(cs, fixed, margins)
    return out


def combined():
    n, p, z, b, q = [Form(int(i == j) for i in range(6)) for j in range(1, 6)]
    base = [n, 1-50000*n, p, z-p, 2-2000*n-5*z, b, 4-b]
    k = (p+11*n)*F(1, 2)
    out = {"grouped": vertices(base+[3*p+6*n-b], [q], {
        "length": 1-2*n-k, "curve": 1+p-8*n-2*z-3*k, "errors": 1+p-4*n-b-k})}
    line = base+[b-3*p-6*n, 1+p-b-20*n]
    out["line"] = vertices(line, [q], {"curve": 1+p-11*n-2*z, "errors": 1+p-5*n-b})
    sharp = base+[b+20*n-1-p, q]
    band = sharp+[5*b-6, q-n, 5*b-6-38*(q-n), 38*q+6-5*b]
    phases = {"direct": (sharp+[6-5*b], [q]),
              "combined": (band+[48-25*b], []),
              "peak": (sharp+[25*b-48, q-n, 3-25*q, n+25*q-3], [])}
    u, w = p+q+5*n, 1+2*z-2*p
    for phase, (region, fixed) in phases.items():
        for index, r in enumerate((b, q+1+2*z)):
            side = (b-q-1-2*z) if index == 0 else (q+1+2*z-b)
            if phase == "peak" and index == 1:
                continue
            cs = region if phase == "peak" else region+[side]
            if not any(x and all(c.at(x) >= 0 for c in cs) for x in
                       (solve(fixed+list(sub)) for sub in combinations(cs, 5-len(fixed)))):
                continue
            v = 8*n+r-1-2*p
            j = 14*n+b-1-2*p
            margins = {"windows": 1-5*n-q}
            if phase == "peak":
                margins.update(vertical=b-q-1-2*z, separation=b+4*q-4*u,
                               eight=3*b+28*q-n-13*u-3*v-2*w,
                               coarse=43*b-n-118*u-43*v-16*w)
            else:
                margins.update(tangent=b-2*z-2*q,
                               linear=b+3*q-3*u,
                               quadratic=b+2*q-n-j-4*u,
                               six=b+15*q-n-6*u-2*j-v)
            if phase == "direct":
                margins.update(unlifted=b-4*u)
            if phase == "combined":
                margins["coarse"] = 559*b-n-1534*u-253*j-306*v-208*w
                margins["rounding"] = 1-10*q
            out[phase+"_"+str(index)] = vertices(cs, fixed, margins)
    return out


def sums(r, s, check_slots):
    """Count each monomial directly. No closed form or simplification."""
    d = U = W = H = V = J = 0
    for j in range(s+1):
        for i in range(r+2*j+1):
            d += 1
            U += i
            W += j
            H += min(j, i//2)
            V += min(j, (r+2*j-i)//2)
            if check_slots:
                g, f = min(j, max(r-i, 0)), min(j, (r+2*j-i)//2)
                check(0 <= g <= f <= j and i+g <= r+2*(j-f), "support")
                J += g
    check(H == V, "reverse depth")
    return [d, U, W, H]+([J] if check_slots else [])


def coarse():
    R = fmpz_mpoly_ctx.get(("x", "t", "Z", "A", "C"), "lex")
    x, t, Z, A, C = R.gens()
    tests = 0
    for h in range(6):
        for i in range(4):
            for j in range(h+1, 9):
                previous = (Z*t+A*x+C)**h*x**i*t**(j-h-1)
                change = Z*t*previous+C*previous+A*x*previous
                check(change == x**i*(Z*t+A*x+C)**(h+1)*t**(j-h-1),
                      "one more residual")
                tests += 1
    # Test the whole triangular transformation, including the determinant.
    rng = Random(2311)
    nonsingular = 0
    for r, s in ((0, 3), (6, 5), (9, 7), (10, 9), (12, 10)):
        z, a, c, shift = -2, 19, 33, -7
        shape = [(i, j) for j in range(s+1) for i in range(r+2*j+1)]
        pts = list(zip(rng.sample(range(-555, 556), len(shape)),
                       rng.sample(range(-655, 656), len(shape))))
        mat = fmpz_mat([[u**i*v**j for i, j in shape] for u, v in pts])
        slope = [min(j, max(r-i, 0)) for i, j in shape]
        moves = [min(j, (r+2*j-i)//2) for i, j in shape]
        changed = fmpz_mat([[u**i*v**(j-e)*(v-shift)**(e-h)*(z*(v-shift)+a*u+c)**h
                             for (i, j), h, e in zip(shape, slope, moves)] for u, v in pts])
        D = int(mat.det())
        check(D and int(changed.det()) == D*z**sum(slope), "skew determinant")
        nonsingular += 1
    totals = {}
    for r, s, n, factor, degrees in (
            (28, 24, 1325, 50, [741, 370, 266]),
            (118, 102, 22763, 1751, [1534, 767, 559, 253]),
            (2108, 2664, 12720045, 25440090, [1317, 790, 542])):
        v = sums(r, s, len(degrees) == 4)
        check(v == [n]+[factor*x for x in degrees], ("shape", v))
        totals[str((r, s))] = v
    return {"degrees_d_U_W_H_and_optional_J": totals, "exact_skew_dets": nonsingular,
            "one_step": tests}


def valuation(n, p):
    check(n, "finite valuation")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def thin(u, t, n):
    return [1, u, u*u]+[t*u**i for i in range(n-3)]


def fine():
    rng = Random(8201)
    result = {}
    for n in (6, 8):
        gain = comb(n, 2)
        smooth, singular = [], []
        for p in (13, 17, 19, 37, 71):
            b, a = 72, 1
            for crossing in (False, True):
                X = b if crossing else 1
                pts = []
                for k in range(1, n+1):
                    # A node and a nonsingular parabola. The CRT step is exact.
                    stride = p*k*pow(b, -1, p*p)
                    if crossing:
                        sign = (-1)**k
                        u = sign+b*((p*k-sign)*pow(b, -1, p*p) % (p*p))
                        t = sign*u
                        check(u*u == t*t and t % p == 0, "node")
                    else:
                        t = 1+b*(stride % (p*p))
                        u = t*t-1
                        check(t % p == 1 and gcd(2*t, p) == 1, "simple root")
                    check(u % p == 0 and ((X+u)**2*t-a) % b == 0, "both moduli")
                    pts.append((u, t))
                d = int(fmpz_mat([thin(u, t, n) for u, t in pts]).det())
                reduced = []
                for u, t in pts:
                    q = ((X+u)**2*t-a)//b
                    reduced.append(thin(u, t, 5)+[q*u**i for i in range(n-5)])
                check(d == int(fmpz_mat(reduced).det())*b**(n-5), "integral quotient")
                if crossing:
                    singular.append(valuation(d, p))
                else:
                    check(d % (b**(n-5)*p**gain) == 0, "joint divisibility")
                    smooth.append(valuation(d, p))
        check(min(smooth) == gain and max(singular) < gain, "sharpness at smooth points")
        for _ in range(48):
            us = rng.sample(range(-40, 40), n)
            c = rng.choice([1, -3, 2, 5])
            vals = [c*u**3-5*u*u+u+4 for u in us]
            mat = fmpz_mat([thin(u, v, n) for u, v in zip(us, vals)])
            vand = prod(y-x for x, y in combinations(us, 2))
            check(int(mat.det()) == c**(n-3)*vand != 0, "cubic exclusion")
            if n == 8:
                T = rng.randrange(-1000, 1000)
                changed = [thin(x, v-T, 6)+[x**3*v, x**4*v] for x, v in zip(us, vals)]
                check(int(fmpz_mat(changed).det()) == int(mat.det()), "three translations")
            if n == 6:
                z, A, C = rng.sample(range(-55, -1), 3)
                part = [thin(x, z*t+A*x+C, 5)+[x*x*t] for x, t in zip(us, vals)]
                check(int(fmpz_mat(part).det()) == z*z*int(mat.det()), "slope")
        result[str(n)] = {"graph_tests": 48, "smooth_vp": smooth, "crossing_vp": singular}
    return result


def prime_powers(n):
    p = 2
    while n > 1:
        if n % p == 0:
            e = valuation(n, p)
            yield p, e
            n //= p**e
        p += 1


def labels():
    # Here d*t = d*(1+h*u)+c*u^2. Enumerate every solution in a period
    # of length D*b. K can be smaller or larger than b, even with gcd(a,b)=1.
    groups = triples = count = 0
    examples = {}
    top = 0
    for b in (1, 2, 7, 8, 11, 17, 25, 27, 32, 49, 64, 72, 75, 101, 125, 243, 343, 625):
        for d in (1, 2, 3, 8, 12, 25):
            for h in (-2, 1):
                for c in (-d, 1, 2, 3*d, 4*d, 5*d, 7, 13):
                    K = b*d//gcd(b*d, c)
                    check(K*c % (b*d) == 0, "denominator")
                    pts = []
                    for u in range(b*d):
                        num = d*(1+h*u)+c*u*u
                        if ((1+u)**2*num-d) % (b*d) == 0 and num % d == 0:
                            pts.append((u, num//d))
                    count += len(pts)
                    for p, e in prime_powers(K):
                        labels_p = {u % (p**((e+3)//4)) for u, _ in pts}
                        top = max(top, len(labels_p))
                        check(len(labels_p) <= 4, "too many residue classes")
                        groups += 1
                        for x, y in combinations(sorted(set(u for u, _ in pts))[:18], 2):
                            if (x-y) % p**((e+3)//4) == 0:
                                check((x-y)**4 % p**e == 0, "fourth-power class")
                    if len(pts) < 3:
                        continue
                    key = ("smaller" if K < b else "larger" if K > b else "equal")
                    if key not in examples and K > 1 and b > 1:
                        examples[key] = {"b": b, "d": d, "c": c, "h": h, "K": K, "points": pts[:3]}
                    for (x, t), (y, v), (z, w) in combinations(pts[:14], 3):
                        gaps = (y-x, z-x, z-y)
                        delta = prod(gaps)
                        Q, U = min(gaps), max(gaps)
                        Z, A, C = 2*x+3, 2*t, -t*(4*x+3)
                        J = max(abs(Z*j+A*i+C) for i, j in ((x, t), (y, v), (z, w)))
                        check(c*delta == d*(t*(z-y)-v*(z-x)+w*(y-x)), "interpolation")
                        check((b*delta) % K == 0, "index cost")
                        check(abs(c)*Z*Q**2 <= 3*d*J, "curvature")
                        check(3*J*U**4 >= b*Z*Q**2 or K > U**4, "diameter")
                        triples += 1
    check(top == 4 and len(examples) == 3 and triples > 0, "range of label tests")
    return {"examples": examples, "local_counts": groups, "largest": top,
            "points": count, "triples": triples}


def scales():
    bins = 0
    for N in (4, 11, 100, 501):
        for P in (1, 2, 4, 25, 40, 81, 306, 1120):
            K = (isqrt(P)+1)*N**4
            for b in (1, 8, 9, P**3, (P*N*N)**3-1, (P*N*N)**3):
                G = (isqrt(b)+1)*N**2
                check(((G-1)//K)**3 < b, "end bin separation")
                check((K*N)**2 <= N**11*P, "bin cost")
                bins += 1
    beta = (29+F(1, 50001))/10
    theta = beta/(beta+1)
    check(beta == F(145003, 50001) and theta == F(145003, 195004) > F(29, 39),
          "initial progressions")
    check(F(39, 29) > 1/theta and F(29, 78) < theta/2, "least and return")
    return {"bins": bins, "step": str(beta), "modulus": str(theta),
            "error_exponent": str((1-theta)/(4*50001)), "least": str(1/theta),
            "return": str(theta/2), "height": "19/5", "length": "5/19"}


def run():
    ctx.threads = 1
    info = {"coarse": coarse(), "minors": fine(), "quadratic": labels(), "scales": scales()}
    print("Checked monomials, nonzero minors and residue labels.")
    info["standard"] = exponents()
    info["combined"] = combined()
    counts = [sum(t["vertices"] for t in info[d].values()) for d in ("standard", "combined")]
    check(counts == [91, 111], ("vertex totals", counts))
    print("Certified the two systems of inequalities by exact vertex enumeration.")
    return info


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "frames.json")
