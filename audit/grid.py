"""Exact checks of prime collection, covering, and the finite divisor construction."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from math import gcd, factorial, isqrt, lcm, prod

from spacing import check, compare, factor


def at(f, z):
    v = 0
    for c in reversed(f):
        v = v*z + c
    return v


def block():
    # Test the stronger lcm form, and also reconstruct a saved product.
    tested = hits = 0
    for d in range(1, 5):
        for f in product(range(-2, 3), repeat=d+1):
            if f[d] == 0:
                continue
            for x in (-17, -2, 0, 19):
                saved = {}
                values = []
                for t in range(1, 12):
                    v = abs(at(f, x+t-1))
                    if not v:
                        break
                    values.append(v)
                    for p, e in factor(v).items():
                        saved[p] = max(saved.get(p, (0, 0)), (e, v))
                    P = prod(v for _, v in saved.values())
                    bound = (factorial(t)**2*lcm(*values))**d * abs(f[d])**t
                    check(P % lcm(*values) == 0 and P <= max(values)**len(saved), "save")
                    check(bound % prod(values) == 0, ("block", f, x, t))
                    tested += 1
                    hits += len(saved)
    return dict(blocks=tested, prime_columns=hits)


def geometry():
    # q need not be prime. Check the actual sets of hits and missing translates.
    tested = dense = visits = 0
    for q in range(2, 34):
        for u, b in product(range(q), repeat=2):
            hist = [0]*q
            for t in range(q):
                hist[(b+t*u) % q] += 1
            count = 0
            g = gcd(q, u)
            for r, z in enumerate(hist, 1):
                count += z
                check(count <= r+g, "linear visits")
                visits += 1
        for w in (2, 4, 7, 13):
            for seed in range(4):
                slopes = [(i*i*seed+3*i+seed) % q for i in range(w)]
                offsets = [(i**3+seed*i+2*seed) % q for i in range(w)]
                cost = sum(gcd(u-v, q) for u, v in product(slopes, repeat=2))
                total = [0]*(q+1)
                best = q
                for t in range(q):
                    rows = [(u*t+b) % q for u, b in zip(slopes, offsets)]
                    best = min(best, cyclic(rows, q))
                    h = [rows.count(i) for i in range(q)]
                    cell = [0]*q
                    for r in range(1, q+1):
                        for x in range(q):
                            cell[x] += h[(r-1-x) % q]
                        check(sum(cell) == w*r, "first moment")
                        total[r] += sum(z*z for z in cell)
                for r in range(1, q+1):
                    check(total[r] <= (w*r)**2 + r*cost, "second moment")
                    tested += 1
                    if (w*r)**2 > q*cost:
                        check(best <= 2*r, "cover")
                        dense += 1
    return dict(visit_tests=visits, moment_bounds=tested, covers=dense)


def cyclic(rows, q):
    s = sorted(rows)
    return max(b-a for a, b in zip(s, s[1:]+[s[0]+q]))


def primes():
    a = 2
    while True:
        if all(a % t for t in range(2, isqrt(a)+1)):
            yield a
        a += 1


def derivative(f):
    return [j*c for j, c in enumerate(f)][1:]


def lift(f, b, k, z):
    # Direct digit correction at composite bases too.
    g = derivative(f)
    inv = pow(at(g, z), -1, b)
    m = b
    z %= b
    for _ in range(1, k):
        a, r = divmod(at(f, z), m)
        check(r == 0, "lift")
        z += m*((-a*inv) % b)
        m *= b
    check(0 <= z < m and at(f, z) % m == 0, "root")
    return z


def digest(*numbers):
    return sha256(",".join(map(hex, numbers)).encode()).hexdigest()


def witness(f, n, k):
    pp, pairs = [], []
    H = 2**n
    for p in primes():
        if k*f[1] % p:
            roots = [u for u in range(p) if at(f, u) % p == 0 and at(derivative(f), u) % p]
            if len(roots) >= 2:
                pp.append(p)
                pairs.append([lift(f, p, k, u) for u in roots[:2]])
                if len(pp) == 6*n:
                    break
    q = prod(pp)
    P, L = q**k, q**(k-1)
    cost = 2**len(pp)*prod(p+1 for p in pp)
    check(H**2 * 3**len(pp) < 4**len(pp) and cost <= q*3**len(pp), "pair costs")
    # Freeze most coordinates. Covering by this subset certifies the full table.
    rows = [0]
    for i, (p, key) in enumerate(zip(pp, pairs)):
        m = p**k
        other = P//m
        e = other*pow(other, -1, m)
        choices = key if i < n+5 else key[:1]
        rows = [(a+e*u) % P for a in rows for u in choices]
    check(len(set(rows)) == 2**(n+5), "distinct rows")
    check(all(at(f, a) % P == 0 for a in rows), "crt table")
    for t in range(1, 51):
        gap = cyclic([(a//L+t*a) % q for a in rows], q)
        if H*gap < 4*q:
            break
    check(H*gap < 4*q and t < q, "uniform coverage")
    v = 1+t*L
    z = q+(-t*pow(k*f[1], -1, q)) % q
    b = L*z
    w = at(f, b)
    U = w**k
    check(P <= b < 2*P and b <= w <= b**len(f), "regular")
    check(U*v % P == 1 and gcd(w, at(derivative(f), b)) == 1, "tune")
    r = lift(f, w, k, b)
    y = (-1-r*v) % P
    j, a = min(((y+v*A) % P, A) for A in rows)
    x, D = r+U*(1+j), w*q
    check((x-a) % P == 0 and x % U == r, "two moduli")
    check(P**k <= x < (2*P)**(len(f)*k+1) and H*j < 6*P, "size")
    check(at(f, x) % D**k == 0 and H*x < 8*D**k, "joint certificate")
    if len(f) == 4:
        check((216*x+2)**3-2 == 6*at(f, x), "cubic progression")
    if f == [1, 2, 2]:
        check((2*x+1)**2+1 == 2*at(f, x), "quadratic progression")
    return dict(f=f, n=n, k=k, primes=len(pp), max_prime=pp[-1], rows=len(rows),
                multiplier=t, x_bits=x.bit_length(), D_bits=D.bit_length(),
                ratio_floor=D**k//x, sha256=digest(q, t, w, y, a, x, D))


def run():
    tests = []
    for f in ([1, 3, 2], [1, 2, 2], [1, 432, 46656, 1679616]):
        for n, k in ((4, 2), (6, 3), (8, 5), (9, 7), (10, 9)):
            tests.append(witness(f, n, k))
    return dict(block=block(), geometry=geometry(), examples=tests)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    compare(parser.parse_args().record, run(), "grid.json")
