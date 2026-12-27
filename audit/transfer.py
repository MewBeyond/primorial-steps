"""Rational polynomial audit. Requires python-flint 0.9.0.

Use a differential interpolation system independent of polynomial lifting.
Coprimality modulo one good prime gives a characteristic-zero certificate
only when both polynomial degrees survive reduction.
"""

from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from math import comb, gcd

from flint import fmpq as Q, fmpq_mat, fmpq_poly as P, nmod_poly

from spacing import check, compare

X = P([0, 1])


def quotient(a, b):
    q, r = divmod(a, b)
    check(r.is_zero() and q*b == a, "nonzero remainder")
    return q


def kernel(r, n):
    z = P([Q((-1)**i*comb(n, i), r*i+1) for i in range(n+1)])
    S = z / z(1)
    check(S(1) == 1 and S + r*X*S.derivative() == (1-X)**n/z(1), "coefficients")
    quotient(X*S**r-1, (X-1)**(n+1))
    return S


def small_factor(r, k):
    G = X*kernel(r, k-1)(X**r)
    W = quotient(G-1, (X-1)**k)
    T = quotient(X**r-1, X-1)
    h = k*W + (X-1)*W.derivative()
    check(h == h.leading_coefficient()*T**(k-1), "differential equation")
    check(W.degree() == (r-1)*(k-1) and W.gcd(W.derivative()).is_one(), "residual")
    return G, W


def interpolant(F, k):
    # H' = F^(k-1) U, deg U < d-1. The remaining constraint is H = X modulo F.
    d = F.degree()
    power = F**(k-1)
    basis = [P([1])] + [(power*X**j).integral() for j in range(d-1)]
    rem = [B % F for B in basis]
    matrix = fmpq_mat([[B[j] for B in rem] for j in range(d)])
    v = matrix.solve(fmpq_mat([[X[j]] for j in range(d)]))
    H = sum((v[i, 0]*B for i, B in enumerate(basis)), P([]))
    check(H.degree() < k*d and (H-X) % F == 0 and H.derivative() % power == 0, "lift")
    return H


def radical_degree(G):
    for p in (1000003, 1000033, 1000037):
        g = nmod_poly(G.numer(), p)
        h = g.derivative()
        if g.degree() == G.degree() and h.degree() == G.degree()-1 and g.gcd(h).degree() == 0:
            return g.degree(), p
    return quotient(G, G.gcd(G.derivative())).degree(), 0


def digest(poly):
    return sha256(",".join(str(t) for t in poly.coeffs()).encode()).hexdigest()


def lifting(F, k, a, m):
    F = P(F.numer())
    d = F.degree()
    check(F.gcd(F.derivative()).is_one(), "reduced")
    H = interpolant(F, k)
    c = next(t for t in range(d+1) if F(t) != 0)
    z = a if F(c)**k*F.leading_coefficient()**k > 0 else a-m
    if F(c)**k*F.leading_coefficient()**k > 0:
        z += m*(int(((H(c)-z)/m).floor())+1)
    else:
        z -= m*(int(((z-H(c))/m).floor())+1)
    Y = H+(z-H(c))/F(c)**k*F**k
    check(Y.degree() == k*d and Y.leading_coefficient() > 0 and Y(c) == z, "direction")
    G = quotient(F(Y), F**k)
    size, p = radical_degree(G)
    check((d-1)*(k*d-1) <= size <= k*d*(d-1), "degree bounds")
    t = c + m*int(Y.denom())
    y = Y(t)
    check(y.denom() == 1 and (int(y)-a) % m == 0, "progression")
    check(int(F(y))*int(G.denom()) == int(F(t))**k*int(G.numer()(t)), "specialization")
    return dict(k=k, d=d, h=H.degree(), g=G.degree(), radical=size, good_prime=p,
                H_digest=digest(H))


def chains(r, k):
    ell = k//r
    G, W = small_factor(r, k)
    B = kernel(k, ell-1)(1-G**r)
    Y = (G**r-1)*B**k
    A = G*(X**r-1)*B
    b = 1+r*(k-1)
    J = r*b*(1+k*(ell-1))
    e = (J-1)//(k-1)
    check(Y(0) == -1 and Y.degree() == J and (k-1)*A.degree()+1 == J, "trees")
    # Divide the two fibers separately to keep coefficients small.
    quotient(Y, ((X**r-1)*B)**k*W)
    quotient(Y+1, G**k)
    t = int(G.denom())*int(kernel(k, ell-1).denom())*2
    u, v, w = Y(t), A(t), W(t)
    check(u.denom() == 1 and v.denom() == 1 and w.denom() == 1, "integral evaluations")
    x = max(int(u), -int(u)-1)
    a, rem = divmod(abs(int(v)), int(kernel(k, ell-1).denom()))
    check(rem == 0, "outer denominator")
    if k == 9 and r == 3:
        check(x*(x+1) % (int(v)**k*int(w)) != 0, "missing denominator control")
    check(x > 0 and a > 0 and x*(x+1) % (a**k*int(w)) == 0, "integer divisibility")
    D = gcd(x, a)
    check(x % D**k == 0 and (x+1) % (a//D)**k == 0, "split")
    return dict(r=r, k=k, J=J, e=e, d=W.degree(), x_bits=x.bit_length(), W_digest=digest(W))


def exponents():
    tests = profiles = 0
    examples = []
    for k in range(3, 101):
        for r in range(2, k+1):
            if k % r:
                continue
            b = 1+r*(k-1)
            J = (k*k-r*(k-1))*b
            e = b+r+r*b*(k//r-1)
            d = (r-1)*(k-1)
            alpha = Fraction(1)
            last = 1
            mult = 1
            for h in range(7):
                v = (alpha+k*e)/J
                check(last < v < Fraction(k, k-1), "strict gain")
                if h == 0:
                    check(v == Fraction(k*J-1, (k-1)*J), "tree exponent")
                if h == 1 and (k, r) in ((7, 7), (9, 3)):
                    examples.append([k, r, str(last), str(v), str(Fraction(k, k-1)-v)])
                for L in range(2, 19):
                    D = k*(L-v)
                    target = Fraction(k*((k-1)*L-k), k*((k-1)*L-k)+k-1)
                    check(1 > D/(1+D) > target, "spacing projection")
                    profiles += 1
                tests += 1
                last = v
                mult *= k*d
                alpha += Fraction(1, mult)
                d = k*d*(d-1)
    check(examples == [[7, 7, "351/301", "88453/75852", "41/75852"],
                       [9, 3, "1603/1425", "230833/205200", "17/205200"]], "fractions")
    return dict(examples=examples, rates=tests, projections=profiles)


def run():
    for p in (1000003, 1000033, 1000037):
        check(all(p % i for i in range(2, 1001)), "prime for reduction")
    trees = [chains(r, k) for k in range(3, 11) for r in range(2, k+1) if k % r == 0]
    results = [lifting(f, k, 2, 7) for f in [1+X**2, X**2+X-1, 2-X**3, X**4+X-7]
               for k in range(2, 8)]
    for r, k in [(3, 9), (7, 7)]:
        G, W = small_factor(r, k)
        step = 2*int(G.denom())*int(kernel(k, k//r-1).denom())
        results.append(lifting(W, k, 0, step))
    F = X**2-1
    Y = interpolant(F, 2)+F**2/8
    G = quotient(F(Y), F**2)
    check(Y(1) == 1 and G.degree() == 4 and radical_degree(G) == (3, 0), "double root")
    return dict(chains=trees, lifts=results, inseparable_quotient=[4, 3], exponents=exponents())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "transfer.json")
