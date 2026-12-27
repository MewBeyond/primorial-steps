"""Exact four-term search ranges. H is the first integer with
rad(d)^12409 < 2^(1000*(H-34)). All factors of the gcd are accounted for.
"""
from math import prod

def powerful(x):
    return all(x % p or x % (p*p) == 0 for p in (2,3,5,7,11,13,17,19,23,29,31))

def ranges():
    for d in range(2,37,2):
        rad = prod(p for p in (2,3,5,7,11,13,17) if d%p == 0)
        H = 34 + ((rad**12409).bit_length()+999) // 1000
        if H > 98 or (1 << (1000*(H-34))) <= rad**12409:
            raise ArithmeticError("height")
        for g in range(1,d+1):
            if d%g or not powerful(g):
                continue
            K = {47:1024,67:8192,76:32768,82:65536,90:262144,
                 93:327680,95:393216,98:524288}[H]
            yield d,g,H,K

if __name__ == "__main__":
    for case in ranges():
        print(*case)
