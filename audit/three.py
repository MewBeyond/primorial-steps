"""Independent coefficient and integer checks for the three fixed-length exponents."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb, factorial, gcd, isqrt, prod

from spacing import add, check, compare, factor, mul, power, qpow


def scales():
    # Direct factorizations. Use the smallest constant valid for the point.
    charges = scales = lower = 0
    for m,a,b in product(range(2,10),range(1,37),range(1,18)):
        if gcd(a,b)>1:
            continue
        terms = [a+i*b for i in range(m)]
        f = [factor(x) for x in terms]
        factors = sum(f,Counter())
        H,R,r = terms[-1],prod(factors),prod(factor(b))
        F = prod(terms)
        for k in range(2,11):
            T = prod({p for row in f for p,e in row.items() if e<k})
            D = prod(p**e for p,e in factors.items() if e>=k)
            I = prod(p**e for row in f for p,e in row.items() if e>=k)
            check((F*T**(k-1))%R**k==0 and D%I==0, ("charge",m,k,a,b))
            charges += 1
            u = k*((k-1)*m-k)
            v = u+k-1
            w,s,c = max(v,k*k),max(0,u+k-k*k),max(0,u-k*k)
            for t in (1,2,5):
                W = H*(R*r)**t
                C = (H**((m-1)*t)+W-1)//W
                check(D**((k-1)*t)<=(C*H)**k*(r*H)**(k*t), "full divisor")
                lower += 1
                for g in (T**k,(2*T)**k,2**(k+1)*T**k):
                    N,d,X = a*g,b*g,g*H
                    # Cancel the large common powers of g. Also check the
                    # uncancelled inequalities on a separate subgrid below.
                    check(v-u==k-1, "scale identity")
                    M = a**k*g**(v-u)*r**(k*k)
                    E = (C*H)**(k*k)
                    direct = m<=4 and a<=10 and k<=5 and t==1
                    check(H**((u+k)*t)<=E*M**t, ("three scales",m,k,a,b))
                    if direct:
                        check(X**(u+k)<=E*N**k*g**v*r**(k*k), "direct weighted")
                    for value,j,l in [(d,u,w),(N,s,s+k-1),(g,c,c+k-1)]:
                        check(l>=j and value%g==0, "division")
                        check(H**(j*t)<=E*(g**(l-j)*(value//g)**l)**t, ("projection",m,k,a,b))
                        if direct:
                            check(X**j <= E*value**l, "direct projection")
                    scales += 1
    return dict(charges=charges,full_parts=lower,weighted=scales,projections=3*scales)


def lifts():
    out = {}
    for p,unit,D,offset,stride in [(5,(3,1),8,1,6),(11,(2,1),3,2,20)]:
        indices = []
        n = offset
        for h in range(1,121):
            M = p**h
            P = p*M
            x,y = qpow(unit,n,D,P)
            test = (lambda x,y: x*x+1) if p==5 else (lambda x,y: 3*y-1)
            check((x*x-D*y*y)%P==1 and test(x,y)%M==0, (p,h,"root"))
            step = stride*(M//p)
            check(qpow(unit,step,D,P)==(1,M), (p,h,"tangent"))
            choices = [j for j in range(p)
                       if test(*qpow(unit,n+step*j,D,P))%P==0]
            check(choices == [((3 if p==5 else 1)*(test(x,y)//M))%p], (p,h,"digit"))
            indices.append(n)
            n += step*choices[0]
        for h in (2,4):
            x,y = qpow(unit,indices[h-1],D)
            check(x*x-D*y*y==1 and test(x,y)%(p**h)==0, "exact division")
            if p==5:
                z,T = x*x-1,(x*x+1)//(p**h)
                check(z==8*y*y and T*T*(z+2)==T**3*p**h, "third term")
            else:
                z = x*x-1
                T = (3*z-1)//(p**h)
                check(z==3*y*y and T*T*(3*z-1)==T**3*p**h, "fourth term")
        out[str(p)] = dict(digits=len(indices),first=indices[:6],last=indices[-1])
    z,w = 682,61
    for j in range(150):
        a,d = (z-1)**2,2*z
        check(a+d==125*w*w and a+2*d==(z+1)**2 and d*d<=4*(a+2*d), "negative norm")
        z,w = 930249*z+125*83204*w,83204*z+930249*w
    out["negative_norm"] = 150
    return out


def duplications():
    u,v = 25,24
    square = []
    while v.bit_length() <= 80000:
        A,B,C,D = 6*v,u+4*v,2*(u+v),3*u
        check(B-A==C-B==D-C!=0 and gcd(A,abs(B-A))<=6, "four terms")
        check(v%6==0 and gcd(u,v)==1 and all(isqrt(t)**2==t
              for t in [u,v//6,u+v,u+4*v]), "four classes")
        square.append([v.bit_length(),1 if B>A else -1,gcd(A,abs(B-A))])
        u,v = (u*u-4*v*v)**2,4*u*v*(u+v)*(u+4*v)
    # Work with signed cube roots instead of the forms themselves.
    x,y,z = 1,5,1
    cubes = []
    while abs(z).bit_length() <= 80000:
        A,B = x**3,y**3
        check(A+B==126*z**3 and gcd(x,y)==1 and (x*y)%2, "cube relation")
        i,j,k = sorted([abs(A),abs(B),abs(A+B)])
        check(i<j and i+j==k and gcd(i,j)==1 and gcd(2*i,j-i)<=2, "reorder")
        cubes.append([k.bit_length(),1 if x*y>0 else -1,gcd(2*i,j-i)])
        x,y,z = x*(A+2*B),-y*(2*A+B),z*(A-B)
    return dict(square=square,cube=cubes)


def power_coeffs(k,h):
    # Use the exact binomial expansion, including the small periodic unit.
    C = [(1,0),(0,1),(-1,0),(0,-1)] if h==0 else [(1,0),(0,1),(-1,-1)]
    return [[comb(k,j)*C[j%len(C)][i] for j in range(k+1)] for i in [0,1]]


def eval_poly(c,x,y):
    d = len(c)-1
    return sum(t*x**(d-i)*y**i for i,t in enumerate(c))


def norm_powers():
    n = shapes = 0
    for h in [0,1]:
        for k in range(4-h,97,4-h):
            P,Q = power_coeffs(k,h)
            X,Y = add(P,Q),add(P,Q,-1-h)
            lhs = add(add(mul(X,X),mul(Y,Y)),mul(X,Y),h)
            rhs = [(2+h)*c for c in power([1,-h,1],k)]
            check(lhs==rhs and Q[0]==Q[-1]==sum(Q)==0, ("norm polynomial",h,k))
            n += 1
            for j in range(1,16):
                v = j*(h+2)
                u = 6*k*v+1
                x,y = eval_poly(X,u,v),eval_poly(Y,u,v)
                R = u*u-h*u*v+v*v
                check(gcd(x,y)==1 and x>y>0, ("coprime",h,k,j))
                a,b = x**k,y**k
                check((a-b)%(u*v*(u-v)*R**k)==0 and (a-b)%(h+2)==0, "charge")
                shapes += 1
    return dict(symbolic=n,point_checks=shapes)


def closed(n,A,B,C):
    # Independent binomial expression for the cyclic form, no recurrence.
    tail = [0]*(n+1)
    for i in range(n+1):
        term = mul(power(B,i),power(C,n-i))
        s = (-1)**(n-i)*comb(n+i,i)*comb(2*n-i,n-i)*factorial(n)
        tail = add(tail,term,s)
    return mul(power(A,2*n+1),tail)


def cyclic_forms():
    # Homogeneous coefficient vectors in a,b with c=-a-b.
    A,B,C = [1,0],[0,1],[-1,-1]
    items = [(A,B,C),(B,C,A),(C,A,B)]
    E = mul(mul(A,B),C)
    V = mul(mul(add(A,B,-1),add(B,C,-1)),add(C,A,-1))
    R = [1,1,1]
    seq = []
    fD = -2
    margin,fQ = 3,9
    checks = 0
    for n in range(42):
        k = 2*n+1
        a,b,c = row = [closed(n,*args) for args in items]
        check(not any(add(add(a,b),c)), ("cyclic sum",n))
        check(not any(a[-k:]) and a[-k-1]!=0, ("exact order",n))
        if n>0:
            y = seq[-1][0]
            derivative = [t*(len(a)-i-1) for i,t in enumerate(a[:-1])]
            check([2*t for t in mul(R,derivative)]==
                  add([(3*n+1)*t for t in mul([2,1],a)],
                      mul(mul(B,E),y),3-27*n*n), ("flow",n))
            if n>1:
                for j in range(3):
                    check(row[j]==add([-(2*n-1)*t for t in mul(V,seq[-1][j])],
                          mul(mul(E,E),seq[-2][j]),27*(n-1)**2-3), ("recurrence",j,n))
            check(add(mul(a,seq[-1][1]),mul(b,y),-1)==
                  [fD*t for t in mul(power(E,2*n-1),R)], ("determinant",n))
            fD *= 3-27*n*n
            fQ *= (27*n*n-3)*9**4
            margin *= (2*n-1)*54
        seq.append(row)
        if n%2:
            check(eval_poly(a,-2,1)==0, ("extra root",n))
            cap = abs(fD)*margin**(3*(2*n+1))*fQ
            for t in range(1,11):
                v = t
                u = (n+2)**2*v+1
                X,Y,Z = u+v,u-2*v,v-2*u
                s,m,l = (eval_poly(p,X,Y) for p in row)
                g = gcd(s,l)
                check(m<0 and l<0 and s>0 and s+l+m==0 and cap%g==0, ("loss",n,t))
                check((8**k*s*m*l)%(u*v*(u-v)*(X*Y*abs(Z))**k)==0, "transport")
                checks += 1
    return dict(indices=len(seq),max_degree=len(a)-1,point_checks=checks)

def propagated():
    rows = []
    for k in range(3,49):
        for method in [0,1,2]:
            if method<2:
                if k%(4-method):
                    continue
                n,d,r = 0,k*k,2*(k+1)
            else:
                n = (k-1)//2
                if k%4!=3:
                    continue
                d,r = 3*n+1,3
            p,e = 0,1
            for j in range(1,31):
                p,e = p+r*e,d*e
                check((k-1)*p+2==2*e,"exponents")
                a = k*(3*e-k*p)
                for m in range(3,19):
                    c = k*((k-1)*m-k)-k*k
                    check((k-1)*a==c*e+2*k*k and a>=0, "extension")
                    a += k*e
            rows.append([k,method,d])
    return dict(constructions=rows,steps=30*len(rows),comparisons=30*16*len(rows))


def run():
    return dict(projections=scales(),units=lifts(),low=duplications(),powers=norm_powers(),
                cyclic=cyclic_forms(),rates=propagated())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    compare(args.record,run(),"three.json")
