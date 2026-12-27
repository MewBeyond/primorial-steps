"""Exact checks of the two-window estimates, prime support and order tests.
Run directly with Python 3.11 or later. No third-party dependencies.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, gcd, lcm, prod
from pathlib import Path
import json
import re

BASE = Path(__file__).resolve().parents[1]
FILE = BASE / "checks" / "extended.json"


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def prime_sieve(n):
    factors = [dict() for _ in range(n+1)]
    primes = []
    for p in range(2, n+1):
        if factors[p]:
            continue
        primes.append(p)
        q = p
        while q <= n:
            for i in range(q, n+1, q):
                factors[i][p] = factors[i].get(p, 0) + 1
            q *= p
    return primes, factors


primes, fac = prime_sieve(32768)


@lru_cache(None)
def P(n):
    require(n <= primes[-1], "sieve range")
    return prod(p for p in primes if p <= n)


def log2_enclosure():
    # log 2 = 2*atanh(1/3), using the first 22 terms.
    lo = sum(Q(2, (2*h+1)*3**(2*h+1)) for h in range(22))
    hi = lo + Q(2, 45 * 3**45) * Q(9,8)
    require(Q(693147180,10**9) < lo < hi < Q(693147181,10**9), "log two")
    require(32*lo > 20 and 2**32 <= 8*10**9, "threshold")
    require(360*hi <= 500*(Q(1,2) - Q(1,3200)), "lower class cost")
    require(361*lo >= 500*(Q(1,2) + Q(1,3200)), "upper class cost")
    require(60**2 < 19**2 * 10, "twenty times the triple exponent")
    return {"terms": 22, "lower": str(lo), "upper": str(hi)}


def costs():
    prices = [ceil(max(Q((e+1)**6, p**e) for e in range(9))) for p in primes if p < 64]
    require(prices == [2076,193,33,15,7,5,4,4,3,3,3,2,2,2,2,2,2,2], "price table")
    require(10**6 < 2*9**6 and prod(prices) <= 2**49, "monotonicity and product")
    for b in range(1,len(fac)):
        require(prod(x+1 for x in fac[b].values())**6 <= 2**49*b, ("divisor count", b))
    # (32 tau(qb))^12 <= (2^79 qb)^2 and q^2 <= m, b <= 2 L^2 m^2.
    require(6*5+49 == 79 and 2*(79+1) == 160, "cost for one divisor sum")
    require(160 + 4 <= 192 and 8*(4+64) <= 3*192, "powers of two")
    require(Q(1,16)+2*Q(1,32) == Q(1,8), "three branches")
    require(32*Q(1,8)+3 == 7 and 7*9 < 8*(9-1), "final product")
    # If 2^r >= 2 then 2^(r+1) >= r+2. The linear margins are increasing in L.
    for v in [1,2]:
        for L in [0,1,3,8,64]:
            if v + L > 0:
                require(3*6*(L+v) > 8*2*(L+v), "power cap margin")
    return {"prices":prices,"product":prod(prices),"divisor_tests":len(fac)-1}


def slopes():
    m = 2**33
    n = m-1
    require((3*m-2)//2 >= 8000000000, "smallest class argument")
    require(3**1000 < 2**2000 and 4*722*m + 2000 <= 2890*m, "doubled estimate")
    require(2890*m + Q(1000*m,256) + 4000*m < 7000*n, "first cap")
    require(128*1024**2 <= m, "second square root")
    require(2890 + Q(1000,256) + Q(4000,1024) < 2899, "second cap")
    require(720*(3*m-2+(3*m-3)/Q(2)) > 2899*m and 720*Q(9,2)>2899, "thirds")
    tests = [(4,2,2000,1000,5), (5,5,2320,2320,5),
             (7,7,2750,2750,1), (5,3,2320,1500,2), (8,2,3000,1000,0)]
    out = []
    for b,p,c,d,layers in tests:
        require(b**1000 >= 2**c and p**1000 >= 2**d, ("base", b,p))
        gain = c + d*sum(Q(1,p**e) for e in range(1,layers+1))
        margin = (gain-2899)*n - 2899 - d*layers
        require(gain > 2899 and margin > 0, ("slope", b,p))
        out.append([b,p,str(gain),str(margin)])
    # Pair product as a polynomial in i,j. The coefficient of (i-j)^2 is b+1.
    for b in range(2,55):
        diag, cross = (b+1), (b+1)**2 + 1 - (b+2)**2
        require(cross == -2*diag, ("reflection", b))
    return {"columns":["base","prime","slope","initial_margin"],"rows":out}


def four_identity():
    def poly(indices):
        a = [1]
        for j in indices:
            a = [x+j*y for x,y in zip(a+[0],[0]+a)]
        return a
    a,b = poly([0,2,2,2]), poly([1,1,1,3])
    require([y-x for x,y in zip(a,b)] == [0,0,0,2,3], "difference of products")
    require(4*511 - (2*512+512) == 508, "quadratic cost")
    require(3*4*511 - 512*(4+6) == 1012, "higher cost")
    require(2*512 == 1024 and 2*2*256 == 1024, "support exponents")
    checked = 0
    for x in range(1,154):
        for y in range(1,157):
            if gcd(x,y) != 1:
                continue
            u=x*(x+2*y)**3
            z=x+3*y
            v=(x+y)**3*z
            F=x*(x+y)*(x+2*y)*z
            require(3%gcd(u,v) == 0 and F**3%(u*v) == 0 and z**4 <= 27*v,
                    ("four terms", x,y))
            checked += 1
    return {"left":a, "right":b, "coprime_samples":checked}

def support_short():
    src = (BASE/"lean"/"Steps"/"SupportShort.lean").read_text(encoding="utf8")
    Q0 = int(re.search(r"modulus : ℕ :=\s*(0x[0-9a-f]+)", src)[1],16)
    require(Q0 == P(331), "smooth modulus")
    result = []
    for m in range(4,9):
        n = m-1
        require(n**n <= 256**(n-(m+1)//2), "short bound")
        total = nonstandard = 0
        best = None
        for b in range(1,256//n+1):
            for a in range(1,257-b*n):
                if gcd(a,b) != 1:
                    continue
                total += 1
                U = [a+i*b for i in range(m)]
                supp = set().union(*(fac[x] for x in U))
                R = prod(supp)
                require(R == gcd(Q0,prod(U)), "exact support")
                require((R <= P(m)) == (b == 1 and a <= m and P(a+n) <= P(m)), "short iff")
                if b != 1 or a > m:
                    nonstandard += 1
                    item=(R,a,b)
                    best = item if best is None else min(best,item)
        result.append([m,total,nonstandard,*best])
    for m in range(9,9+192):
        # Six and 64 have common period 192. Each period adds 32 omitted slots.
        require(9+6*(m//64) <= m and 6*3 < 192, "excluded odd slots")
    return {"columns":["m","coprime","outside","minimum_outside","a","b"],"rows":result}


def shapes():
    count = checks = odd = density = classes = 0
    for a in range(1,44):
        for b in range(1,41):
            if gcd(a,b) != 1:
                continue
            for m in range(4,33):
                n=m-1
                U=[a+i*b for i in range(m)]
                count += 1
                H=U[-1]
                M=lcm(*U)
                support=set().union(*(fac[x] for x in U))
                R=prod(support)
                require(H**n <= n**n*M <= n**n * H**len(support), "exact chord")
                if H >= m*m:
                    density += 1
                    require(2*len(support) >= m, "density")
                W=P(m)*2**(m//64)
                require((R <= W) == (b == 1 and a <= m and P(H) <= W), "support")
                if b == 3 and a <= m:
                    classes += 1
                    v = 3*m-2
                    marked = [p for p in primes if p <= v and
                              (p%3 == a%3 or (p%3 == (-a)%3 and 2*p <= v))]
                    require(M % prod(marked) == 0, "thirds")
                if a >= m:
                    require(prod(U) >= factorial(n)*(b+2)**n, "reflected product")
                for k in [2,3,4,6,11]:
                    need={p for u in U for p,e in fac[u].items() if e < k}
                    T=prod(need)
                    if H < 2**k:
                        require(T == R, "saturation")
                    if H <= m**k:
                        require((T*P(m))%R == 0, "support power")
                    if b == 2 and a <= m and m >= 6:
                        odd += 1
                        require(2*T == P(H), "odd support")
                    tail=prod(U[-4:])
                    tailrad=prod(set().union(*(fac[x] for x in U[-4:])))
                    for r in range(1,min(k,4)+1):
                        require(tail*T**(r-1) % tailrad**r == 0, "last four")
                    checks += 1
    require(prod(p for x in [5,7,9,11,13] for p,e in fac[x].items() if e==1) * 2 != P(13),
            "m=5 failure in odd identity")
    return {"primitive_shapes":count,"order_instances":checks,"high_shapes":density,
            "odd_widths":odd,"thirds":classes}


def dilates():
    # Directly factor every scaled term in an independent, smaller rectangle.
    tests = positive = 0
    for m in range(4,11):
        for a in range(1,18):
            for b in range(1,14):
                if gcd(a,b)>1:
                    continue
                terms=[a+i*b for i in range(m)]
                for k in (2,3,4):
                    base=prod({p for x in terms for p,e in fac[x].items() if e<k})**k
                    for g in range(1,201):
                        real=all(e>=k for x in terms for e in fac[g*x].values())
                        prediction=all(e>=k for e in fac[g].values()) and g%base==0
                        require(real == prediction, ("shape",m,a,b,k,g))
                        positive += real
                        tests += 1
    return {"fixed_shape_tests":tests, "positive":positive}


def run():
    return {"costs":costs(),"log_two":log2_enclosure(),"slopes":slopes(),
            "four":four_identity(),"short_support":support_short(),
            "shapes":shapes(),"dilates":dilates()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    data = run()
    encoding = json.dumps(data,indent=2,sort_keys=True)+"\n"
    if args.record:
        FILE.write_text(encoding,encoding="utf8",newline="\n")
    require(FILE.read_text(encoding="utf8")==encoding, "report mismatch")
    print("Matched checks/extended.json")
    print(data["shapes"])
    print(data["dilates"])
