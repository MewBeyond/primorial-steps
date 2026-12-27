"""Independent integral and polynomial checks for the two determinants.

Columns are expanded by the binomial theorem in one pass. All three
253 by 253 determinants are evaluated, without interpolation,
using exact integers. Tests of local analyticity include a singular
counterexample to the version without the derivative condition.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial, gcd, prod
from random import Random

from flint import ctx, fmpz_mat, fmpz_poly
from spacing import check, compare


def shape(r, s):
    return [(i, j) for j in range(s+1) for i in range(r+2*j+1)]


def depth(i, j):
    return min(i//2, j)


def room(r, i, j):
    return min((r+2*j-i)//2, j)


def symbolic(r, s):
    # A key (k,l,z,w) denotes u^k t^l X^z a^w.
    basis = shape(r, s)
    index = {ij: k for k, ij in enumerate(basis)}
    terms, nonzero = 0, 0
    for col, (i, j) in enumerate(basis):
        e = depth(i, j)
        f = defaultdict(int)
        for h in range(e+1):
            for z in range(2*(e-h)+1):
                k, l = i-2*h-z, j-h
                f[k, l, z, h] += comb(e, h)*(-1)**h*comb(2*(e-h), z)
                check(0 <= k and 0 <= l and index[k, l] <= col, "support")
        check(f[i, j, 0, 0] == 1, "diagonal")
        check(sum(index[k, l] == col for k, l, z, h in f) == 1, "unique pivot")
        terms += len(f)
        nonzero += bool(e)
        # Compare exact specializations, including zero and negative entries.
        for u, t, x, a in ((2, 1, -9, -3), (-3, 7, 15, 101), (0, 0, 5, 1)):
            direct = u**(i-2*e)*t**(j-e)*((u+x)**2*t-a)**e
            val = sum(c*u**k*t**l*x**z*a**h for (k, l, z, h), c in f.items())
            check(direct == val, "binomial expansion")
    sums = [sum(i for i, _ in basis), sum(j for _, j in basis),
            sum(depth(i, j) for i, j in basis)]
    powers = [room(r, i, j) for i, j in basis]
    check(sum(powers) == sums[2], "equal depths after reversal")
    for col, ((i, j), e) in enumerate(zip(basis, powers)):
        for d in range(1, e+1):
            check(index[i, j-d] < col, "translated support")
        check((17-23)**e*17**(j-e) == sum(comb(e, d)*17**(j-d)*(-23)**d
                                          for d in range(e+1)), "mixed expansion")
    return {"translated_raw": [sum(powers), sums[1]-sum(powers)], "columns": len(basis), "modified": nonzero, "expanded_terms": terms,
            "degrees_u_t_divisibility": sums}


def digest(n):
    return sha256(hex(int(n)).encode("ascii")).hexdigest()


def exact_large():
    r, s, a, b, x = 12, 10, 5, 72, 11
    cols = shape(r, s)
    rng = Random(253)
    # All abscissas are different, all b-units. Shifted ordinates
    # include both signs. No bits of the two answers enter the input.
    rows = [(u, (a*pow((x+u)**2, -1, b)) % b + b*(rng.getrandbits(7)-64))
            for u in range(-380, 381) if gcd(x+u, b) == 1][:len(cols)]
    check(len(rows) == 253, "point count")
    raw = fmpz_mat([[u**i*t**j for i, j in cols] for u, t in rows])
    converted = []
    for u, t in rows:
        q, rem = divmod((x+u)**2*t-a, b)
        check(rem == 0, "bad modular point")
        converted.append([u**(i-2*e)*t**(j-e)*q**e for i, j in cols
                          for e in (depth(i, j),)])
    d1, d2 = int(raw.det()), int(fmpz_mat(converted).det())
    check(d1 != 0 and d1 == d2*b**1045, "coarse determinant identity")
    U, V = (max(abs(t[i]) for t in rows) for i in range(2))
    check(abs(d1) <= factorial(253)*U**3003*V**1485, "archimedean bound")
    T = -2371
    mixed = fmpz_mat([[u**i*(t-T)**h*t**(j-h) for i, j in cols
                       for h in (room(r, i, j),)] for u, t in rows])
    d3 = int(mixed.det())
    check(d1 == d3, "partial translation, determinant")
    spread = max(abs(t-T) for _, t in rows)
    check(abs(d3) <= factorial(253)*U**3003*spread**1045*V**440,
          "mixed archimedean bound")
    return {"T": T, "translated_radius": spread, "mixed_hex_sha256": digest(d3),
            "a": a, "b": b, "x": x, "row_count": len(rows), "U": U, "V": V,
            "det_bits": abs(d1).bit_length(), "raw_hex_sha256": digest(d1),
            "quotient_hex_sha256": digest(d2)}


def recover():
    # On the exact curve y^2 = 1 + u the first dependent column is y^2.
    # Recover the relation by nullspace and compare every coefficient.
    cols = shape(12, 10)
    rows = [(z*z-1, z) for z in range(1, 121)]
    n = cols.index((0, 2))+1
    mat = fmpz_mat([[u**i*t**j for i, j in cols[:n]] for u, t in rows])
    check(mat.ncols() == n and mat.rank() == n-1, "rank of prefix")
    basis, dim = mat.nullspace()
    check(dim == 1, "nullspace dimension")
    coef = [int(basis[i, 0]) for i in range(n)]
    check(coef[-1] != 0, "last column")
    for k, a in enumerate(coef):
        check(a == (1 if k == n-1 else -1 if k < 2 else 0)*coef[-1], "relation")
    # A triple root needs differentiation twice before the derivative test.
    T = fmpz_poly([0, 1])
    for u, t in rows:
        g = (T**2-u-1)**3
        for _ in range(3):
            check(g(t) == 0, "multiplicity lost")
            g = g.derivative()
        check(g(t) == 6*(2*t)**3, "derivative")
    return {"rows": len(rows), "first_dependent_column": n, "multiplicity": 3}


def valuation(n, p):
    check(n != 0, "zero valuation input")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def row(u, t):
    return [u**i for i in range(4)]+[t*u**i for i in range(6)]


def local(p, crossing=False):
    # The binomial series for sqrt(1+u) gives a lift independent of
    # the iteration in the proof. The crossing uses both signs of t = u.
    a, b, x = 1, 72, 72 if crossing else 1
    modulus = p**45
    coeff = F(1)
    poly = []
    for j in range(45):
        poly.append(coeff.numerator*pow(coeff.denominator, -1, modulus) % modulus)
        coeff *= (F(1, 2)-j)/(j+1)
    g = fmpz_poly(poly)
    for i, c in enumerate((g*g-1-fmpz_poly([0, 1])).coeffs()[:45]):
        check(c % modulus == 0, ("residual", i))
    pts = []
    for k in range(1, 11):
        # Exact integral solutions, including both branches of the node.
        # CRT fixes the residue of the parameter modulo b and p^2.
        if crossing:
            sign = (-1)**k
            u = sign + b*((p*k-sign)*pow(b, -1, p*p) % (p*p))
            t = sign*u
            check(t*t == u*u and u > 0, "crossing")
        else:
            t = 1 + b*(p*k*pow(b, -1, p*p) % (p*p))
            u = t*t-1
            check(u > 0 and t*t == 1+u and (t-int(g(u))) % modulus == 0, "exact lift")
        check(((x+u)**2*t-a) % b == 0, "second modulus")
        check(t % p == (0 if crossing else 1), "same residue pair")
        check((t*t-(u*u if crossing else 1+u)) % modulus == 0, "on curve")
        pts.append((u, t))
    d = int(fmpz_mat([row(u, t) for u, t in pts]).det())
    check(d % b**4 == 0, "b^4")
    vp = valuation(d, p)
    if crossing:
        check(vp == 27, "missing singular control")
    else:
        evaldet = int(fmpz_mat([row(u, int(g(u))) for u, _ in pts]).det())
        vand = prod(v-u for i, (u, _) in enumerate(pts) for v, _ in pts[i+1:])
        check(valuation(vand, p) == 45 and evaldet % vand == 0, "Vandermonde")
        check((evaldet-d) % modulus == 0 and d % (modulus*b**4) == 0, "lift")
    return {"prime": p, "valuation": vp, "det_hex_sha256": digest(d)}


class Monomial(tuple):
    """Exponents in the independent variables P, Q, m, N, b, V."""

    def __mul__(self, other):
        return Monomial(a+b for a, b in zip(self, other, strict=True))

    def __truediv__(self, other):
        return self*other**(-1)

    def __pow__(self, n):
        return Monomial(n*a for a in self)


def margins():
    P, Q, m, N, b, V = [Monomial(int(i == j) for i in range(6)) for j in range(6)]
    U = P*Q*N**5
    h = m**2*P**2/(N**5*b)
    v = V*m*P**2/(N**2*b)
    z = b**3/(N*m**8)
    q, lo = Q**10/m, m/(N*Q**10)
    # Equality of signed exponent vectors. All bracketed ratios are at
    # most one and N^r/m is strictly smaller than one for r < 50000.
    diameter = (U**5/b)**2
    check(diameter == h**5*z*q*(N**76/m), "diameter")
    big = (N*U**273*V**135/b**95)**30
    check(big == h**45*v**4050*q**819*z**415*(N**49720/m), "first cancellation")
    small = (N*U**21*V**6/(b**4*Q**45))**30
    check(small == h**135*v**180*z**65*lo**71*(N**4351/m)/Q**10, "second cancellation")
    check((N*U**273*V**135/b**95)**11 == N**11*U**3003*V**1485/b**1045,
          "scaling")
    step = (8+F(1, 50001))/3
    theta = step/(1+step)
    eta = (1-theta)/(4*50001)
    check(step == F(400009, 150003) and theta == F(400009, 550012) > F(8, 11),
          "endpoints")
    return {"variables": ["P", "Q", "m", "N", "b", "V"],
            "coarse": list(big), "fine": list(small), "diameter": list(diameter),
            "step_exponent": str(step), "theta": str(theta), "eta": str(eta),
            "return_exponent": str(theta/2), "representative": str(1/theta)}


def run():
    ctx.threads = 1
    small = [symbolic(r, s) for r in range(7) for s in range(8)]
    target = symbolic(12, 10)
    check(target["degrees_u_t_divisibility"] == [3003, 1485, 1045], "totals")
    print("Checked the symbolic transformation and exponent sums")
    info = {"shape": target, "additional_shapes": len(small), "powers": margins(),
            "rank": recover(), "smooth": [local(p) for p in (13, 17, 29, 47)],
            "singular": [local(p, True) for p in (13, 17, 29, 47)]}
    check(any(t["valuation"] == 45 for t in info["smooth"]), "no sharp example")
    print("Checked the lifting and crossing examples")
    info["large"] = exact_large()
    return info


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "curve.json")
