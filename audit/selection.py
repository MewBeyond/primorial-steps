"""Independent tests of the modulus and residue selection results.

All comparisons use integers or rational numbers, including the long
product races. No logarithms are evaluated numerically. Python 3.11+.
"""
from argparse import ArgumentParser
from array import array
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import json

FILE = Path(__file__).resolve().parents[1] / "checks" / "selection.json"
LIMIT = 1_000_000
KEEP = 112


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def sieve(limit):
    field = bytearray(b"\1") * (limit + 1)
    field[0:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if field[p]:
            field[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i, flag in enumerate(field) if flag]


def units(b):
    return [r for r in range(1, b+1) if gcd(r, b) == 1]


def comparisons():
    # The direct unit sum is checked against inclusion-exclusion on harmonic sums.
    N = 1100
    h = [Q(0)]
    for n in range(1, N+1):
        h.append(h[-1] + Q(1,n))
    P = sieve(N)
    ps = set(P)
    avg = [None, None] + [(h[i]-1)/(i-1) for i in range(2, N+1)]
    value = {}
    for b in range(1, N+1):
        u = units(b)
        x = sum(Q(b, j) for j in u)/len(u)
        fac = [p for p in P if b % p == 0]
        numer, den = Q(0), 0
        for i in range(len(fac)+1):
            for l in combinations(fac, i):
                d = prod(l)
                numer += (-1)**i * (b//d)*h[b//d]
                den += (-1)**i * (b//d)
        require(den == len(u) and numer == x*den, ("inclusion-exclusion", b))
        require(x >= h[b] + sum(avg[p] for p in fac), ("prime gains", b))
        if b in ps:
            require(x == h[b] + avg[b], ("prime rate",b))
        p = isqrt(b)
        if p*p == b and p in ps:
            require(x == h[b] + (h[b]-h[p])/(p-1), ("square rate",b))
        value[b] = x
    for b in range(3,N+1):
        require(value[b] > value[max(p for p in P if p < b)], ("last prime", b))
    require(len(set(value.values())) == N, "pairwise distinct rational rates")
    squares = [p*p for p in P if p*p <= N]
    require(all(value[x] < value[y] for x,y in zip(squares, squares[1:])), "square order")

    # Use a suffix scan to check uniqueness directly over the tested moduli.
    best = P[-1]
    for b in range(best-1, 1, -1):
        require(value[b] != value[best], ("unique", b))
        if value[b] < value[best]:
            best = b
        require(best == next(p for p in P if p >= b), ("threshold", b))

    # Each interval is certified independently by a rational inequality.
    rows = [
        (16,17,4,5,17),
        (18,19,4,5,19),
        (20,23,4,5,23),
        (24,24,4,5,29),
        (25,29,5,5,29),
        (30,31,5,5,31),
        (32,35,5,6,37),
        (36,41,6,6,41),
        (42,47,6,6,47),
        (48,53,7,6,53),
        (54,61,7,6,61),
        (62,71,8,7,71),
        (72,83,9,7,83),
        (84,97,9,7,97),
        (98,113,10,7,113),
        (114,131,11,8,131),
        (132,151,12,8,151),
        (152,173,13,8,173),
        (174,197,14,8,197),
        (198,223,14,8,223),
        (224,251,15,8,251),
        (252,283,16,9,283),
        (284,317,17,9,317),
        (318,353,18,9,353),
        (354,397,19,9,397),
        (398,443,21,9,443),
        (444,491,22,9,491),
        (492,520,22,10,521),
    ]
    prev = 15
    gaps = []
    for l,r,j,e,p in rows:
        require(l == prev+1 and r >= l and 2 <= j and r < (j+1)**2, l)
        require(r <= 2**e and r <= p and p in ps, (r,p))
        slack = avg[j] - Q(p-l,l) - Q(7*e,10*(l-1))
        require(slack > 0, ("interval", l))
        gaps.append((slack,l))
        prev = r
    require(prev == 520, "cover")
    return {"distinct_rates":len(set(value.values())), "last_modulus":N, "last_threshold":P[-1], "intervals":len(rows),
            "minimum_slack":str(min(gaps)[0]), "at_left_endpoint":min(gaps)[1],
            "rates":{str(b):str(value[b]) for b in range(1,18)}}


def separation():
    triples = [
        (18,21,11,13,17),
        (22,25,13,17,19),
        (26,33,17,19,23),
        (34,45,23,29,31),
        (46,73,37,41,43),
        (74,133,67,71,73),
        (134,225,113,127,131),
        (226,397,199,211,223),
        (398,765,383,389,397),
        (766,1501,751,757,761),
        (1502,2977,1489,1493,1499),
        (2978,5925,2963,2969,2971),
    ]
    primes = set(sieve(6000))
    prev = 17
    for l,r,p,q,s in triples:
        require(l == prev+1 and s < l <= r < 2*p, ("coverage",l))
        require(p < q < s and {p,q,s} <= primes and p*q*s > (2*p)**2, ("witness",l))
        prev = r
    require(prev >= 4095, "upper range")
    for t in range(32,256):
        require(2**t >= (128*(t+1))**2, t)
    # Test the isolation of each surviving term modulo an upper-half prime.
    n = 250
    tests = 0
    U = [set(units(i)) for i in range(n+1)]
    for b in range(2,n+1):
        d = factorial(b)
        upper = [p for p in range(b//2+1,b) if p in primes]
        for a in range(1,b+1):
            v = sum(d//j for j in U[a])
            for p in upper:
                c = d//p
                require(c%p and (v - c*(p in U[a]))%p == 0, ("residue",a,b,p))
                tests += 1
    return {"coverage":[18,prev], "triples":len(triples), "last_factorial":n,
            "modular_isolations":tests}


def early():
    # Distinguish simple occurrences from membership in the complete radical.
    # The support from actual terms is compared with the congruence formula.
    nmax = 6000
    P = sieve(nmax)
    rad = [set() for _ in range(nmax+1)]
    simple = [set() for _ in range(nmax+1)]
    for p in P:
        for n in range(p,nmax+1,p):
            rad[n].add(p)
            if n % (p*p):
                simple[n].add(p)
    checks = eq = reps = 0
    for b in range(1,25):
        U = units(b)
        prime_data = [(p,pow(p,-1,b)) for p in P if gcd(p,b)==1]
        for m in (4*(b+1),4*(b+1)+1,6*(b+1),209):
            prior, prev = {}, {}
            for a in range(1,m+1):
                if gcd(a,b) != 1:
                    continue
                end = a+(m-1)*b
                require(end <= nmax, end)
                seq = range(a,end+1,b)
                full = set().union(*(rad[t] for t in seq))
                need = set().union(*(simple[t] for t in seq))
                pool = {p for p,inv in prime_data if (a*inv % b or b)*p <= end}
                require(full == need == pool, ("coverage",m,a,b))
                r = a % b or b
                if a <= b:
                    exact = [p for j in U for p in P if j*p <= b*m and (j*p-a)%b == 0]
                    require(len(set(exact)) == len(exact) and set(exact)==pool,
                            ("representative", m,a,b))
                    support = prod(pool)
                    multiple = lcm(*seq)
                    factor = lcm(*range(1,isqrt(end)+1))
                    require(multiple % support == 0 and (support*factor**2) % multiple == 0
                            and factor <= 4**isqrt(end), ("lcm",m,r,b))
                    prior[r] = pool
                    reps += 1
                require(prior[r] <= pool, ("nested",m,a,b))
                if a > b:
                    require(prior[r] <= pool and prev[r] <= pool, ("monotone",m,a,b))
                prev[r] = pool
                eq += prior[r] == pool
                checks += 1
    return {"lcm_sandwiches":reps, "shapes":checks, "representatives":reps, "unchanged_support":eq}


def direct_ratio(b, m, pset):
    # For small test lengths, use division of the original terms, not slots.
    products = []
    for r in units(b):
        support = set()
        for i in range(m):
            n = r+i*b
            for p in pset:
                if p*p > n:
                    break
                if n % p == 0:
                    support.add(p)
                    while n % p == 0:
                        n //= p
            if n > 1:
                support.add(n)
        products.append(prod(support))
    if b in (3,4,6):
        def D(x, a):
            return prod(p for p in pset if p <= x and p%b == a)
        x, y = b*m, b*m//(b-1)
        require(products[0]*D(x,b-1)*D(y,1) == products[1]*D(x,1)*D(y,b-1),
                ("two scales",b,m))
    return products


def races(b, P, trace=None):
    # A product changes at length ceil(jp/b) for its unique congruence class.
    # The product of all new factors divides the new term and fits in 32 bits.
    R = units(b)
    idx = {r:i for i,r in enumerate(R)}
    size = len(R)
    changes = [array("I",[1])*(LIMIT+1) for _ in R]
    for j in R:
        for p in P:
            n = j*p
            if n > b*LIMIT:
                break
            r = n % b
            if r in idx:
                changes[idx[r]][n//b+1] *= p
    # [lo,hi]*2^shift encloses the product, with lo always KEEP bits.
    lo = [1 << (KEEP-1)]*size
    hi = lo.copy()
    shift = [1-KEEP]*size
    winners = [0]*size
    last = [0]*size
    first = [None]*size
    margin = [0]*size
    old = None
    flips = probes = 0
    sample = set(range(1,51)) | {71,100,117,251,512,997,2048}
    ps = [p for p in P if p <= 2048*b]

    for m in range(1,LIMIT+1):
        for i in range(size):
            t = changes[i][m]
            if t > 1:
                a = lo[i]*t
                s = a.bit_length()-KEEP
                lo[i] = a >> s
                hi[i] = (hi[i]*t + (1 << s) - 1) >> s
                shift[i] += s
                require((R[i]+(m-1)*b)%t == 0, ("factor",m,b,i))
        if m in sample:
            actual = direct_ratio(b,m,ps)
            for i,x in enumerate(actual):
                left, right = max(0,shift[i]), max(0,-shift[i])
                require(lo[i] << left <= x << right <= hi[i] << left, ("interval",m,b,i))
                probes += 1
        if m < 100:
            continue
        # Sorting lower endpoints is exact because they are normalized.
        order = sorted(range(size),key=lambda i:(shift[i],lo[i]))
        for a,c in zip(order,order[1:]):
            # An overlap is fatal, even if it would not affect the winner.
            require(shift[c] >= shift[a] and
                    (shift[c]-shift[a] >= 2 and hi[a].bit_length() <= KEEP+1 or
                     hi[a] < (lo[c] << (shift[c]-shift[a]))), ("overlap",b,m,a,c))
        win, runner, tail = order[0], order[1], order[-1]
        if trace is not None:
            trace[0][m], trace[1][m] = R[win], R[tail]
        winners[win] += 1
        last[tail] += 1
        if first[win] is None:
            first[win] = m
        if old is not None and old != win:
            flips += 1
        old = win
        # Certify the second product exceeds the least by a factor 2^floor(sqrt(m)).
        d = shift[runner]-shift[win]-isqrt(m)
        if d >= 0 and ((d >= 2 and hi[win].bit_length() <= KEEP+1) or
                       hi[win] < (lo[runner] << d)):
            margin[win] += 1
    require(sum(winners)==sum(last)==LIMIT-99, "race lengths")
    return {"modulus":b,"residues":R,"least":winners,"greatest":last,"first_least":first,
            "least_by_root_bits":margin,"changes_of_leader":flips,"point_checks":probes}


def run():
    data = {"rates":comparisons(), "distinct":separation(), "products":early(), "lengths":[100,LIMIT],
            "mantissa_bits":KEEP, "races":[]}
    P = sieve(6*LIMIT)
    for b in (3,4,5,6):
        row = races(b,P)
        data["races"].append(row)
        print(row)
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    raw = json.dumps(run(),indent=2,sort_keys=True)+"\n"
    if args.record:
        FILE.write_text(raw,encoding="utf8",newline="\n")
    require(FILE.read_text(encoding="utf8")==raw, "report mismatch")
    print("Matched checks/selection.json")
