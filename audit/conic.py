"""Conic substitutions and rational power charges, independently of the cyclic recurrence."""

from argparse import ArgumentParser
from itertools import product
from math import gcd

from spacing import add, check, compare, mul, power
from three import closed, eval_poly


def substitute(n):
    # Products of coefficient vectors, with the first coefficient at the highest u power.
    a, b, c = [1, 2, -1], [1, -2, -1], [1, 0, 1]
    A, B = power(a, 2), power(b, 2)
    C = [-2*t for t in power(c, 2)]
    check(not any(add(add(A, B), C)), "conic")
    check(add(A,B,-1)==[0,8,0,-8,0], "four rational roots")
    forms = [closed(n, *inputs) for inputs in ((A,B,C), (B,C,A), (C,A,B))]
    check(not any(add(add(forms[0], forms[1]), forms[2])), "conic sum")
    k = 2*(2*n+1)
    for coefs,base in zip(forms,(a,b,c)):
        divisor = power(base,k)
        tmp = coefs[:]
        for j in range(len(coefs)-len(divisor)+1):
            q = tmp[j]
            for i,x in enumerate(divisor):
                tmp[i+j] -= q*x
        check(not any(tmp), ("conic power order",n))
    F = forms[2]
    check(F[0]==F[-1]==sum(F)==sum(F[::2])==0, ("unit roots",n))
    return forms


def allowance(n):
    v,m,f = 2,3,9
    for i in range(1,n+1):
        v *= 27*i*i-3
        m *= (2*i-1)*54
        f *= 9**4*(27*i*i-3)
    return v*m**(3*(2*n+1))*f


def point(n, forms, u, v, D):
    k = 4*n+2
    check(v%6==0 and u>v>0 and gcd(u,v)==1 and u*v*(u-v)%D**k==0, "input")
    a,b,c = u*u+2*u*v-v*v, u*u-2*u*v-v*v, u*u+v*v
    w,r = divmod(a*a-b*b,3)
    z = a*a-w
    check(r==0 and gcd(z,w)==1 and a*a+b*b==2*c*c and z>4*w, "lines")
    L,G,Q = [eval_poly(t,u,v) for t in forms]
    check(L+G+Q==0 and L>-Q>0 and w>0 and Q%w==0, "signs")
    g = gcd(L,-Q)
    C = allowance(n)
    check(C%g==0, "gcd")
    x,y = L//g,-Q//g
    s = a*b*c*D
    H = 24*g**3
    T = s//gcd(s,H)
    check(x*y*(x-y)%T**k==0 and u**6*D<=2*H*T, "clearing")
    return x,y,T


def conic():
    cases = []
    total = 0
    for n in range(1,32,2):
        k = 4*n+2
        forms = substitute(n)
        for D,j in product(range(1,5),range(1,6)):
            v = 6*j*D**k
            u = (64+4*n)*v+1
            x,y,T = point(n,forms,u,v,D)
            total += 1
        p,e = 0,1
        for j in range(32):
            check((k-1)*p+2==2*e and e==(3*k-2)**j, ("rate",j,k))
            p,e = p+6*e,e*(12*n+4)
        cases.append([n,k,len(forms[0])-1,x.bit_length(),T.bit_length()])
    return dict(points=total, rates=32*len(cases), cases_by_index_order_degree_bits=cases)


if __name__=="__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--record",action="store_true")
    compare(cli.parse_args().record, conic(), "conic.json")
