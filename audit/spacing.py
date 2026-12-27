"""Independent integer checks for spacing and individual power divisors.

The default run uses the Python standard library. --deep also forms both
neighbors at the first nontrivial quintic index, using gmpy2 for large integers.
"""

from argparse import ArgumentParser
from collections import Counter
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parents[1] / "checks"


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def mul(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def add(a, b, scale=1):
    z = [0]*max(len(a),len(b))
    z[:len(a)] = a
    for i,c in enumerate(b):
        z[i] += scale*c
    return z


def power(poly, k):
    result = [1]
    for _ in range(k):
        result = mul(result,poly)
    return result


def identities():
    # Coefficient i corresponds to X^(d-i) Y^i in a homogeneous form.
    diff3 = add(mul(power([1,1],3),[5,9]), power([1,2],3), -4)
    check(diff3 == power([1,0,-3],2), "cubic identity")
    diff5 = add(mul(power([1,6,-35],5),[1,-30,253]),
                power([1,0,-77],6),-1)
    E = [77,1540,-1749,-168630,-202125,7425264,7503125,-128304638]
    check(diff5 == [0]*5+[1728*c for c in E], "quintic identity")
    # 3s^2 = ((w+5)^2+2)(w+1)^2 for the second cubic family.
    diff = add(mul([27,10,1],[1,2,1]),[27],-1)
    check(diff == [0]+power([4,1],3), "three-term identity")
    check(mul([-9,1],[81,9,1]) == [-729,0,0,1], "cubic quotient")
    return {"degree_12":diff5, "degree_4":diff3, "shifted_difference":diff}


def qmul(A,B,D,mod=None):
    a,b = A
    c,d = B
    x,y = a*c+D*b*d, a*d+b*c
    return (x%mod,y%mod) if mod else (x,y)


def qpow(A,n,D,mod=None):
    # Left to right. Always start at 1.
    out = (1,0)
    for bit in bin(n)[2:]:
        out = qmul(out,out,D,mod)
        if bit == "1":
            out = qmul(out,A,D,mod)
    return out


def leftover(x,y):
    return x*x - 30*x*y + 253*y*y


def lift(levels):
    # Enumerate the 23 possible digits and locate all roots. Only after
    # that compare with the tangent prediction and the independent orbit.
    unit = (351,40)
    n, indices, digits = 2, [], []
    for h in range(1,levels+1):
        M = 23**h
        modulus = M*23
        x,y = qpow(unit,n,77,modulus)
        check((x*x-77*y*y)%modulus == 1 and (x%23,y%23)==(2,20), h)
        check(leftover(x,y)%M == 0, ("root",h))
        step = 22*23**(h-1)
        R = qpow(unit,step,77,modulus)
        check(R == (1,19*M), ("unit",h))
        roots = []
        state = (x,y)
        for j in range(23):
            if leftover(*state)%modulus == 0:
                roots.append(j)
            state = qmul(state,R,77,modulus)
        check(roots == [9*(leftover(x,y)//M)%23], ("linearization",h,roots))
        check(1 <= n <= M, ("growth",h))
        indices.append(n)
        digits.extend(roots)
        n += step*roots[0]
    z = qpow(unit,n,77,23**(levels+1))
    check(leftover(*z)%23**(levels+1)==0, "terminal root")
    return indices,digits


def deep():
    from gmpy2 import mpz
    n = lift(5)[0][-1]
    check(n == 6001162, n)
    X,Y = qpow((mpz(351),mpz(40)),n,77)
    check(X*X-77*Y*Y==1, "full norm")
    A,D = X*X+6*X*Y-35*Y*Y, leftover(X,Y)
    check(D%23**5==0 and A*D <= 8827*Y**4, "leftover size and valuation")
    x = A**5*D-1
    check(x%(Y**5)==0, "first fifth power")
    check((x+1)%((23*A)**5)==0, "second fifth power")
    check(x.bit_length() < 12*23**5*10, "height")
    return {"exponent":n, "real_bits":X.bit_length(),
            "first_bits":x.bit_length(),
            "first_mod_1000000007":int(x%1000000007),
            "first_sha256_unsigned_big_endian":hashlib.sha256(
                x.to_bytes((x.bit_length()+7)//8,"big")).hexdigest(),
            "two_exact_divisions":True}


def compare(record, data, name):
    raw = json.dumps(data,sort_keys=True,indent=2)+"\n"
    path = HERE / name
    if record:
        path.write_text(raw,encoding="utf-8",newline="\n")
    check(path.read_text(encoding="utf-8")==raw, name)
    print("Matched checks/"+name)

def even_test():
    exact = 0
    modular = 0
    last = []
    for k in range(4,66,2):
        u,W = k+1,1
        for n in range(1,13):
            if k*u.bit_length() > 1200000:
                break
            W *= u
            v = 2*u**k-1
            check(v%k==1, "seed")
            if k*v.bit_length()>1200000:
                break
            x = v**k-1
            check(x%((2*k)**n*W**k)==0, ("gain",k,n))
            check(v <= (k+1)*2**n*W**(k-1), ("growth",k,n))
            check(2*v <= (2*(k+1))**(k**n), ("height",k,n))
            if n%k==0:
                j = n//k
                a,b = (2*k)**j*W,v
                check(x%(a**k)==0 and x+1==b**k, ("pair",k,j))
                check(k**((k-1)*j)*x <= (2**j)*(k+1)*(a*b)**(k-1),
                      ("even endpoint",k,j))
                last.append([k,j,x.bit_length()])
            u = v
            exact += 1
        # A separate higher-depth check of the geometric sum.
        for base in (k+1,3*k+1,7*k+1):
            v = base
            for n in range(1,201):
                v = (2*pow(v,k,2*k*k)-1)%(2*k*k)
                check(sum(pow(v,2*i,k//2) for i in range(k//2))%(k//2)==0,
                      ("geometric quotient",base,k,n))
                modular += 1
    return {"iteration_steps":exact, "quotient_tests":modular,
            "power_divisor_examples":last}


def cubes():
    pairs = []
    for j in (1,2):
        u,v = qpow((7,4),j,3)
        X,Y = qpow((u,v),u*u,3)
        check(X*X-3*Y*Y==1 and X%u**3==0, ("odd power",j))
        x,a,b = 4*X*(X+2*Y)**3, u*(X+2*Y), X+Y
        check(x%a**3==0 and x+1==b**3*(5*X+9*Y), ("cubic pair",j))
        check(u*u*x<=4*(a*b)**2 and u<=x<=4*(3*u)**(4*u*u), ("cube growth",j))
        pairs.append([u,x.bit_length(),isqrt((a*b)**6//x**3)])
    # Modular evaluation of longer powers independently of the expansion.
    for j in range(1,101):
        u,v = qpow((7,4),j,3)
        check(qpow((u,v),u*u,3,u**3)[0]==0, ("cube residue",j))
    for n in range(13):
        X,y = qmul((5,3),qpow((2,1),3*(2**n),3),3)
        w,s = X-5,y*(X-4)
        E = s**4+9*s*s+81
        x,T = s**3-27, 6*(w//2**n)*E
        check(y%3==w%2**n==x%27==0, ("consecutive",n))
        check(3*x*(x+54)==(w+4)**3*w*E and gcd(x, x+54) in (27,54), ("ends",n))
        check(4**n*T*T <= 10368*x**3, ("saving",n))
        check((3*T)**3*(x//27+2)==T**3*(x+54), "rescale")
    return {"examples_by_seed_bits_integer_lower_bound":pairs,
            "odd_power_moduli":100, "three_term_examples":13}


def factor(n):
    out = Counter()
    p = 2
    while p*p <= n:
        while n%p==0:
            out[p] += 1
            n //= p
        p += 1
    if n>1:
        out[n] += 1
    return out


def lower_checks():
    # Choose the *minimum* integer C for each tested tuple, then test
    # the derived inequality both at the minimal scale and a multiple.
    count = 0
    shapes = 0
    for m in range(3,9):
        for a in range(1,33):
            for b in range(1,13):
                if gcd(a,b)!=1:
                    continue
                heights = [a+i*b for i in range(m)]
                H,F = heights[-1],prod(heights)
                fs = list(map(factor,heights))
                rad = prod(factor(F))
                shapes += 1
                for k in range(3,10):
                    A = (k-1)*m-k
                    u = k*A
                    v = u+k-1
                    T = prod({p for f in fs for p,e in f.items() if e<k})
                    check((F*T**(k-1))%(rad**k)==0, ("charge",a,b,m,k))
                    for g in (T**k,(3*T)**k):
                        X,d = g*H,g*b
                        for t in (1,3,5):
                            w = H*(b*rad)**t
                            C = (H**((m-1)*t)+w-1)//w
                            check(X**(u*t)*b**((v-k*k)*t) <= (C*H)**(k*k)*d**(v*t),
                                  ("marked bound",m,k,a,b,t))
                            count += 1
    return {"primitive_shapes":shapes, "marked_inequalities":count}


def pairs():
    total = 0
    for k in range(3,9):
        for x in range(1,4001):
            # Exact largest kth power in each term and the complementary parts.
            a,b = [prod(p**(e//k) for p,e in factor(n).items()) for n in (x,x+1)]
            T = x*(x+1)//(a*b)**k
            check(x*(T**(k-1))*(a*b)**(k*(k-1)) == x**k*(x+1)**(k-1),
                  ("two-term residual",k,x))
            Q = factor(T)
            for z in [x,x+1]:
                vals = factor(z)
                check(all(e+k*Q[p]>=k for p,e in vals.items()), ("scaled",k,x))
            total += 1
    return total


def run():
    indices,digits = lift(160)
    return {"coefficients":identities(), "scaled_pairs":pairs(), "lower":lower_checks(),
            "even":even_test(), "cubic":cubes(), "quintic":{
                "levels":len(digits),"residues_per_level":23,
                "first_indices":indices[:12],"nonzero_digits":len(digits)-digits.count(0),
                "last_index":str(indices[-1])}}


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--deep",action="store_true")
    options = parser.parse_args()
    compare(options.record,run(),"spacing.json")
    if options.deep:
        compare(options.record,deep(),"quintic.json")
