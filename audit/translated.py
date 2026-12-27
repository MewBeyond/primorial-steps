"""Tangent correction, end subdivisions and translated large-window prices."""

from argparse import ArgumentParser
from math import factorial, gcd, isqrt
from random import Random

from flint import arb, ctx, fmpz_mat, fmpz_mpoly_ctx
from boxes import row
from spacing import check, compare


def tangent():
    ring = fmpz_mpoly_ctx.get(("x", "z", "t", "T", "b", "i", "j", "a"), "lex")
    x, z, t, T, b, i, j, a = ring.gens()
    residual = (z*(t-T)+2*T*(x-z))*x**2-z*b*(i-j)-T*(x-z)**2*(2*x+z)
    check(residual == z*((x**2*t-a-b*i)-(z**2*T-a-b*j)), "first derivative")
    rng = Random(845)
    cases, nonzero, loss = 0, 0, None
    for b in (2, 9, 12, 49, 72, 125, 509, 1171):
        for _ in range(50):
            X, a = rng.randrange(100, 3000), 2*b+1
            us = rng.sample([u for u in range(80) if gcd(u+X, b) == 1], 8)
            ts = [a*pow((u+X)**2, -1, b) % b + b*rng.randrange(1, 100) for u in us]
            z, T = us[0]+X, ts[0]
            base = [row(u, t-T, 8) for u, t in zip(us, ts)]
            winds = [z*(t-T)+2*T*(u-us[0]) for u, t in zip(us, ts)]
            corrected = [row(u, w, 8) for u, w in zip(us, winds)]
            partial = [r[:7]+[s[-1]] for r, s in zip(corrected, base)]
            raw, adjusted = int(fmpz_mat(base).det()), int(fmpz_mat(partial).det())
            check(raw % b**2 == 0 and adjusted == z**3*raw, "slope determinant")
            check(abs(adjusted) <= factorial(8)*max(us)**12*max(map(abs, winds))**3
                  * max(abs(t-T) for t in ts), "slope upper bound")
            nonzero += raw != 0
            cases += 1
            if raw and loss is None and int(fmpz_mat(corrected).det()) != z**4*raw:
                loss = {"b": b, "X": X, "u": us, "t": ts, "raw": raw,
                        "adjusted": adjusted, "full": int(fmpz_mat(corrected).det())}
    check(nonzero and loss is not None, "last column necessary")
    return {"tests": cases, "nonzero": nonzero, "overcorrection": loss}


def pieces():
    count, max_bin, max_gap = 0, 0, 0
    for N in (4, 7, 13):
        for P in (1, 2, 7, 23, 191, 5000):
            L = P*N**4
            for b in (1, 5, P**3, (P*N**2)**3, (P*N**2)**3-1):
                G = (isqrt(b)+1)*N**2
                check(2*b*N**3 < G**2 <= N**5*b, "end length")
                # A fixed bin contains at most ceil(G/L) consecutive
                # integers, so test a strict upper bound for the span.
                gap = (G-1)//L
                check(gap**3 < b, "cubic diameter")
                if L < 10000:
                    widths = [((i+1)*G+L-1)//L-(i*G+L-1)//L for i in range(L)]
                    check(sum(widths) == G and max(widths) == gap+1, "bin geometry")
                max_gap = max(max_gap, gap)
                max_bin = max(max_bin, L)
                count += 1
    return {"tests": count, "largest_bin_count": max_bin, "largest_gap": max_gap}

def large_parameters():
    # All powers of two are exact in Arb. The exponents may be very
    # large. Inequalities involving additions are tested outward.
    L = 50010
    stock = (L+1)*4*23000
    N = arb(2)**(stock+1)
    m, Q, B = N**L, N**(L//15), N**12380
    H = m**3*B**2/N**5
    check(factorial(253) < N and 2*N > N and N**50000 <= m and Q**15 == m,
          "supplies")
    check(N**500*H**2 == m**7 and N**50*B**4 < m and H <= (m/N)**4,
          "limiting height")
    # At exact equality the rounding rule would choose B+1. Testing
    # factor 2 here majorizes that choice and avoids subtracting 1
    # from a very large Arb number.
    B *= 2
    check(N**50*B**4 < m, "rounding slack")
    check(N**2126*B**83*Q**368 < m**55 and N**138*B**13 < m**2*Q**20,
          "mixed prices")
    counts = [0]*5
    for e in (0, 1, 200, 6000, 10000, 12380):
        P = N**e
        U = P*N**2
        K = P*N**5
        z = m*P
        low, mid, high = U**3, N**23*P**2*B**4, m*B**2
        edge = U**5 if B**2 < U**5 else B**2
        check(low < edge < mid < high, "ordering")
        for b in (arb(1), low, 2*low, edge, 2*edge, mid,
                  2*mid, high/2, high, H/m):
            V = (N**2*b+2*m*N**4*B**2)/(m*P**2)
            if high <= b:
                A = P*Q*N**5
                W = m*B**2/P**2
                J = (N**2*b+2*m*N**4*B**2*Q*N**3)/(m*P**2)
                check(A**5 < b*Q**5 and J*m*P**2 < N**8*Q*b, "class")
                check(factorial(253)*A**3003*J**1045*W**440 < b**1045, "coarse")
                check(factorial(10)*A**21*J**4*W**2 < b**4*Q**45, "fine")
                counts[0] += 1
            elif mid < b:
                check(factorial(8)*U**12*V**4 < b**2 and U**5 < b, "flat")
                counts[1] += 1
            elif edge < b:
                R = N**8*z*b/(m*P**2)
                check(factorial(8)*U**12*R**3*V < b**2*z**3, "tangent")
                counts[2] += 1
            else:
                if b <= low:
                    Z = P*K*N
                    check(K*N <= m, "number of subdivisions")
                    counts[4] += 1
                else:
                    Z = U
                    check(Z**3 < b, "cubic")
                    counts[3] += 1
                check(Z*N <= z and 24*H*Z**3*N**4 <= z**4 and 32*m*b*Z*N**2 <= z**2,
                      "small step")
    check(min(counts) > 0, "all branches")
    return {"L": L, "N_exponent_base_2": stock+1, "P_exponents_base_N":
            [0, 1, 200, 6000, 10000, 12380], "branches_high_to_low": counts}


def run():
    ctx.threads, ctx.prec = 1, 192
    return {"tangent": tangent(), "endpoints": pieces(),
            "margins": large_parameters(), "precision": 192}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "translated.json")
