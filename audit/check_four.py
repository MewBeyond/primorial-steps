"""Verify the four-term ledger. The quick audit checks recorded statistics.
Pass --programs DIR for independent controls and fresh inclusion-exclusion counts.
Add --full to rerun both complete searches, without reading prior checkpoints.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from subprocess import run
import sys

from four_ranges import ranges

RECORD = Path(__file__).resolve().parents[1] / "checks" / "four.txt"
MASK = 2**64 - 1
COLUMNS = {
    "cf": "d g h cut coeffs pairs sumA sumB conv eq hits",
    "tail": "d g h cut rough streams visits left right moment screened neighbors hits",
    "rays": "d g h cut pairs bases small eq hits",
    "outer": "d g h cut rough streams visits moment screened potential hits",
    "census": "d g h cut mode streams visits left right moment",
    "hit": "d g x_or_z N",
}
KINDS = ("cf", "tail", "rays", "outer")
NAMES = {"cf": "four_pairs", "tail": "four_tail", "rays": "four_outer",
         "outer": "four_outer", "census": "four_census"}


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def invoke(folder, kind, case, *args):
    suffix = ".exe" if sys.platform == "win32" else ""
    prog = (folder / (NAMES[kind] + suffix)).resolve()
    sub = [kind] if kind in ("rays", "outer") else []
    cmd = [str(prog), *sub, *map(str, case), *map(str, args)]
    return run(cmd, check=True, capture_output=True, text=True, encoding="ascii").stdout


def fields(line):
    tag, *data = line.split()
    names = COLUMNS[tag].split()
    require(len(names) == len(data), ("field count", line))
    values = list(map(int, data))
    require(all(0 <= u <= MASK for u in values), "word range")
    return tag, dict(zip(names, values))


def decode(text, kind, case):
    lines = text.strip().splitlines()
    tag, info = fields(lines[-1])
    require(tag == kind and tuple(list(info.values())[:4]) == tuple(case),
            ("case", kind, case, lines[-1]))
    hits = []
    for line in lines[:-1]:
        key, hit = fields(line)
        require(key == "hit" and hit["d"] == case[0] and hit["g"] == case[1], line)
        coord = hit["x_or_z"]
        start = coord * case[1] - (case[0] if kind in ("cf", "tail") else 0)
        require(start == hit["N"], ("coordinates", line))
        hits.append(start)
    require(len(hits) == info.get("hits", 0), "hit total")
    return info, sorted(hits)


def cbrt(x):
    a, b = 0, 1 << ((x.bit_length()+2)//3)
    while a+1 < b:
        m = (a+b)//2
        if m*m*m <= x:
            a = m
        else:
            b = m
    return a


PRIMES = [p for p in range(2,270) if all(p%a for a in range(2,isqrt(p)+1))]


@lru_cache(None)
def rough_count(x, last):
    """Count numbers free of the primes through last by partial sieving."""
    primes = [p for p in PRIMES if p <= last]

    @lru_cache(None)
    def phi(n, i):
        if not i or not n:
            return n
        if primes[i-1] >= n:
            return 1
        return phi(n, i-1) - phi(n//primes[i-1], i-1)

    answer = phi(x, len(primes))
    phi.cache_clear()
    return answer


def check_index(row, outer):
    v = row["d"]//row["g"]
    p = 269 if outer else 257
    top = cbrt(((1 << row["h"]) + 2*v - int(outer)) // (p+1)**2)
    require(row["rough"] == rough_count(top, p), ("index length", row))


def match_census(row, fresh, mode):
    require(fresh["mode"] == mode, "census pairing")
    for key in ("d", "g", "h", "cut", "streams", "visits", "moment"):
        require(fresh[key] == row[key], ("independent census", key, fresh, row))
    if mode == 0:
        require((fresh["left"], fresh["right"]) == (row["left"], row["right"]), row)
        require(max(row["left"],row["right"]) <= row["visits"] <= row["left"]+row["right"],
                "union size")
    else:
        require(fresh["left"]+fresh["right"] == row["visits"], "outer placements")


def dense_tables(limit):
    """Classify every integer by a sieve of simple prime powers.
    kernel is the product of primes of odd valuation, simple the product
    of primes of valuation one. The auxiliary flags see only small primes.
    """
    composite = bytearray(limit+1)
    kernel = [1]*(limit+1)
    simple = [1]*(limit+1)
    flags = [bytearray(limit+1), bytearray(limit+1)]
    for p in range(2,limit+1):
        if composite[p]:
            continue
        for n in range(p+p,limit+1,p):
            composite[n] = 1
        for n in range(p,limit+1,p):
            if n % (p*p):
                simple[n] *= p
                if 5 <= p <= 257:
                    flags[0][n] = 1
                if 5 <= p <= 97:
                    flags[1][n] = 1
            u = n//p
            odd = True
            while u % p == 0:
                odd = not odd
                u //= p
            if odd:
                kernel[n] *= p
    return kernel, simple, flags


def bounded_counts(v, g, cut, outer):
    """Direct residue sets without buckets, bit masks or rough gcds."""
    gap = 3*v if outer and g%3 else v
    values = [a for a in range(1, cut+1)
              if gcd(a,gap) == 1 and all(a%(p*p) for p in range(2,isqrt(a)+1))]
    ps = [p for p in PRIMES if p <= (89 if outer else 73)]
    squares = {p:{(i*i)%p for i in range(1,p)} for p in PRIMES}
    pairs = sa = sb = 0
    for a in values:
        for b in values:
            if gcd(a,b) != 1 or (gap%2 == 0 and (a+gap-b)%8):
                continue
            if any(p>2 and gap%p == 0 and a*b%p not in squares[p] for p in PRIMES):
                continue
            if any((a%p == 0 and b*gap%p not in squares[p]) or
                   (b%p == 0 and -a*gap%p not in squares[p]) for p in ps):
                continue
            if not outer and g*v%3 and (a+v)%3 and (b-v)%3:
                continue
            pairs += 1
            sa += a
            sb += b
    if outer:
        return {"pairs":pairs}
    return dict(coeffs=len(values),pairs=pairs,sumA=sa,sumB=sb)


def dense(case, tables):
    """Evaluate both partitions from the actual integers, not their generators."""
    d,g,h,cut = case
    v = d//g
    X = 2**h
    ker, simple, (screen, early) = tables
    ok = [g%u == 0 for u in simple]
    seq = [i for i in range(1,X+2*v) if ok[i]]
    info = {kind:{} for kind in KINDS}
    hits = {kind:[] for kind in KINDS}
    gap = 3*v if g%3 else v
    for outer,kind in enumerate(("cf","rays")):
        info[kind].update(bounded_counts(v,g,cut,outer))
        info[kind]["eq"] = 0
    for x in seq:
        if not v < x < X or gcd(x,v)!=1:
            continue
        if ok[x+v] and max(ker[x],ker[x+v]) <= cut:
            if d%3 == 0 or (ker[x]+v)%3 == 0 or (ker[x+v]-v)%3 == 0:
                info["cf"]["eq"] += 1
        z = x-v
        if all(ok[z+i*v] for i in range(4)):
            for small,big,a,b in (("cf","tail",x,x+v), ("rays","outer",z,z+gap)):
                count = int(ker[a]>cut)+int(ker[b]>cut)
                hits[big if count else small] += [z*g]*max(1,count)
    info["rays"]["eq"] = sum(z+v<X and gcd(z,gap)==1 and ok[z+gap]
                              and max(ker[z],ker[z+gap]) <= cut for z in seq)
    streams = visits = left = right = moment = screened = neighbors = 0
    for n in seq:
        if ker[n]<=cut or n>=X+v or gcd(n,v)!=1:
            continue
        a = ker[n]
        streams += n == a*(a//gcd(a,g))**2
        first = v<n<X and (d%3 == 0 or n%9 == 0 or (n+v)%9 == 0)
        second = 2*v<n<X+v and (d%3 == 0 or n%9 == 0 or (n-v)%9 == 0)
        if first or second:
            visits += 1
            left += first
            right += second
            moment += (int(first)+2*int(second))*n
            if not (screen[n-v] or screen[n+v]) and (
                    (first and not screen[n+2*v]) or (second and not screen[n-2*v])):
                screened += 1
                neighbors += ok[n-v] and ok[n+v]
    info["tail"].update(streams=streams, visits=visits, left=left, right=right,
                        moment=moment & MASK, screened=screened, neighbors=neighbors)
    streams = visits = moment = screened = 0
    for n in seq:
        a = ker[n]
        if a<=cut or gcd(n,gap)!=1:
            continue
        streams += n == a*(a//gcd(a,g))**2
        for z in (n,n-gap):
            if not 0<z<X-v:
                continue
            if d%3 and (z+v)%9 and (z+2*v)%9:
                continue
            visits += 1
            moment += z
            screened += not any(early[z+i*v] for i in range(4))
    info["outer"].update(streams=streams, visits=visits, moment=moment & MASK,screened=screened)
    return info, hits


def controls(folder):
    height = 18
    tables = dense_tables(2**height+72)
    cases = list(ranges())
    extra_hits = {k:0 for k in KINDS}
    for d,g,_,_ in cases:
        for cut in (1,8,32):
            case = (d,g,height,cut)
            info,hits = dense(case,tables)
            for kind in KINDS:
                row,found = decode(invoke(folder,kind,case),kind,case)
                require(found == sorted(hits[kind]), (kind,case,found,hits[kind]))
                extra_hits[kind] += len(found)
                for k,target in info[kind].items():
                    require(row[k] == target, (kind,case,k,row[k],target))
                if kind in ("tail","outer"):
                    mode = int(kind=="outer")
                    check_index(row,mode)
                    if cut == 32:
                        for split in (12,64):
                            counts,_ = decode(invoke(folder,"census",case,mode,split),"census",case)
                            match_census(row,counts,mode)
    require(all(extra_hits.values()), "all four branches must have a positive control")
    print("Matched direct sieve, 37 parameter pairs, three cuts, all four branches",extra_hits)


def verify_ledger(folder,full):
    lines = iter(RECORD.read_text(encoding="ascii").splitlines())
    sizes = {k:{} for k in KINDS}
    actual = {k:[] for k in KINDS}
    cases = list(ranges())
    require(len(cases) == 37 and len(set(cases)) == 37, "ranges")
    for d,g,h,cut in cases:
        for kind in KINDS:
            mode = int(kind in ("rays","outer"))
            case = (d,g,h,cut*3//4 if mode else cut)
            block = []
            while True:
                line = next(lines)
                block.append(line)
                if not line.startswith("hit "):
                    break
            saved = "\n".join(block)+"\n"
            row,hits = decode(saved,kind,case)
            actual[kind].extend((d,g,n) for n in hits)
            for key in list(row)[4:]:
                sizes[kind][key] = sizes[kind].get(key,0)+row[key]
            if kind in ("tail","outer"):
                check_index(row,mode)
                record = next(lines)+"\n"
                counts,_ = decode(record,"census",case)
                match_census(row,counts,mode)
                if folder:
                    require(invoke(folder,"census",case,mode) == record, ("census",case,mode))
            if full:
                print("Rerunning",kind,*case,flush=True)
                require(invoke(folder,kind,case) == saved,("full search",kind,case))
    require(next(lines,None) is None, "extra data")
    require(actual == {"cf":[(36,36,36)],"tail":[],"rays":[(36,36,36)],"outer":[]}, actual)
    for kind in KINDS:
        print(kind,sizes[kind])
    print("Matched recorded ranges, index sizes, counts, moments and unique hit")
    if folder:
        print("Recomputed 74 inclusion-exclusion records")
    if full:
        print("Reproduced both four-term searches")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--programs",type=Path,help="directory with the four compiled executables")
    parser.add_argument("--controls-only",action="store_true",help="skip the full-size ledger")
    parser.add_argument("--full",action="store_true",help="rerun both complete enumerations")
    args = parser.parse_args()
    if (args.controls_only or args.full) and not args.programs:
        parser.error("provide --programs")
    if args.controls_only and args.full:
        parser.error("incompatible switches")
    if args.programs:
        controls(args.programs)
    if not args.controls_only:
        verify_ledger(args.programs,args.full)


if __name__ == "__main__":
    main()
