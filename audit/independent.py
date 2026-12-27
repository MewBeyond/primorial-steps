"""Independent exact arithmetic for the paper. No imports from the certificate generator."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "lean" / "Steps"
REPORT = ROOT / "checks" / "arithmetic.json"


def check(statement, key):
    if not statement:
        raise ArithmeticError(key)


@lru_cache(maxsize=50000)
def factors(n):
    """Trial division. The empty product covers 1."""
    check(n > 0, "positive inputs")
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def prime(x):
    return x > 1 and factors(x) == ((x, 1),)


@lru_cache(None)
def prim(n):
    return prod(p for p in range(2, n + 1) if prime(p))


def window(n):
    return prim(n) * 2 ** (n // 64)


def next_prime(n):
    p = n + 1
    while not prime(p):
        p += 1
    return p


def short():
    """Factor each term separately, then also evaluate the certificate's weaker statistic."""
    source = (DATA / "SmallData.lean").read_text(encoding="utf-8")
    Q = int(re.search(r"def Q : ℕ := (0x\w+)", source)[1], 16)
    check(Q == prim(331), "short modulus")
    entries = re.findall(r"theorem short(\d+).*?\n  short_sound \(P := (\d+)\)", source)
    check([(int(m), int(p)) for m, p in entries] == [(m, prim(m)) for m in range(4, 25)],
          "short rows")
    counts = []
    best = None
    for m in range(4, 25):
        w = window(m)
        top = m * m
        bad = normal = 0
        for b in range(1, top // (m - 1) + 1):
            for a in range(1, top - (m - 1) * b + 1):
                if gcd(a, b) > 1:
                    continue
                vals = [a + b * i for i in range(m)]
                local = set()
                total = Counter()
                for val in vals:
                    for p, e in factors(val):
                        total[p] += e
                        if e == 1:
                            local.add(p)
                forced = prod(local)
                if b == 1 and a <= m:
                    normal += 1
                    check(forced == prim(a + m - 1), ("interval", m, a))
                    continue
                bad += 1
                global_once = prod(p for p, e in total.items() if e == 1 and p <= 331)
                F = prod(vals)
                G = gcd(F, Q)
                check(global_once == G // gcd(G, F // G), ("singletons", m, a, b))
                check(global_once > w and forced % global_once == 0, ("primitive", m, a, b))
                row = (Fraction(global_once, w), m, a, b)
                if best is None or row < best:
                    best = row
        counts.append([m, normal, bad])
    return {"columns": ["m", "normal", "other_primitive"], "counts": counts,
            "other_primitive_total": sum(x[2] for x in counts),
            "smallest_test_ratio": str(best[0]), "witness_m_a_b": list(best[1:])}


def middle():
    """Read the actual Lean rows and test all prime-power demands by valuation."""
    source = (DATA / "MiddleData.lean").read_text(encoding="utf-8")
    pattern = (r"private theorem span(\d+) .*?\(hl : (\d+) ≤ m\) \(hr : m ≤ (\d+)\).*?"
               r"span_sound \(P := (0x[0-9a-f]+)\)\s+\(rows := \[(.*?)\]\)")
    data = re.findall(pattern, source, flags=re.S)
    index, checks, demands, integers = 25, 0, 0, 0
    endpoints = []
    for tag, lstr, rstr, hexa, table in data:
        l, r = int(lstr), int(rstr)
        check(index == int(tag) == l <= r, ("contiguity", index))
        check(int(hexa, 16) == prim(r), ("primorial", r))
        w = window(r)
        n = l - 1
        lower = 2 ** (n + sum(n // (2**j) for j in range(1, 6)))
        h = r**2 if l < 128 else 64 * (r - 1) - 1
        rows = re.findall(r"\((\d+), (\d+), (0x[0-9a-f]+)\)", table)
        check(rows, ("empty", l))
        for slot, (ct, tt, dd) in enumerate(rows):
            c, t, D = int(ct), int(tt), int(dd, 16)
            checks += 1
            check(t == isqrt(h) and D > 0, ("reservoir", l, slot))
            # Test every integer including composites, without iterated lcm.
            for u in range(2, t + 1):
                integers += 1
                for e in range(2, h.bit_length() + 1):
                    if u**e > h:
                        break
                    demands += 1
                    check(D % u ** (e - int(2*u <= l)) == 0, ("demand", l, h, u, e))
            if c:
                check(w * D < c**n, ("chord", l, h))
                new_h = c * (r - 1) - 1
                check(new_h < h, ("drop", l, h))
                h = new_h
            else:
                check(slot == len(rows) - 1 and w*D < lower, ("contradiction", l, h))
        check(rows[-1][0] == "0", ("terminal row", l))
        index = r + 1
        endpoints.append(r)
    check(index == 16384, "end of covered interval")
    return {"intervals": len(data), "upper_endpoints": endpoints, "reserve_tests": checks,
            "integer_indices": integers, "divisibility_tests": demands}


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def finite_difference():
    """Expand both polynomials in full by binomial convolution. No digit packing needed."""
    columns = {}
    for side in [0, 1]:
        a = [1]
        for j in range(side, 11, 2):
            n = comb(10, j)
            a = convolution(a, [comb(n, i) * j**i for i in range(n + 1)])
        columns[side] = a
    A, B = columns[0], columns[1]
    check(len(A) == len(B) == 513, "both degrees")
    diff = [b - a for a, b in zip(A, B)]
    check(diff[:10] == [0]*10 and diff[10] == factorial(9), "first difference")
    check(min(diff[10:]) > 0, "remainder positivity")
    base = 11**512 + 1
    check(max(sum(A), sum(B)) < base, "coefficient sums")
    check(all(sum((-1)**j * comb(10, j) * j**r for j in range(11)) == 0
              for r in range(10)), "annihilated moments")
    for x in range(1, 25):
        for y in range(1, x + 1):
            if gcd(x, y) != 1:
                continue
            U = prod((x + j*y)**comb(10, j) for j in range(0, 11, 2))
            V = prod((x + j*y)**comb(10, j) for j in range(1, 11, 2))
            check(gcd(U, V) <= factorial(10)**512, "cross gcd")
            quotient, rem = divmod(V-U, y**10)
            check(rem == 0 and 0 < quotient <= base * (x + 10*y)**502, "homogeneous tail")
    check(Fraction(1 + Fraction(1, 511))*511 == 512, "real exponent convention")
    check(511 - (512 - 10 + 1) == 8, "eleven points")
    return {"coefficients_per_column": len(A), "first_unequal_index": 10,
            "first_coefficient_difference": diff[10], "positive_tail_coefficients": len(diff)-10,
            "right_minus_left_at_1_bit_length": sum(diff).bit_length()}


def analytic():
    """Check threshold arithmetic with affine margins and complete residue classes."""
    for n in range(96):
        g = sum(n // 2**i for i in range(6))
        check(0 <= 63*n - 32*g <= 129, ("binary loss", n))
        check(2*g <= 3*(n + n//3), ("slope three", n))
    check(2*(63*3) <= 3*(96 + 96//3), "slope three increment")
    # Each pair (a,b) means the lower bound a*m + b on the exponent margin.
    margins = {
        "window": (64, 12-11-Fraction(6,64), -55),
        "first_cut": (128, 36-11-Fraction(6,64)-24, -36-55),
        "second_cut": (16384, 18-11-Fraction(6,64)-Fraction(24,16), -18-55),
        "last_cut": (16384, Fraction(6*63,32)-11-Fraction(6,64)-Fraction(24,44),
                     -Fraction(6*(63+129),32)-55),
        "large_squares": (2**60, 60-14-45, -60)
    }
    out = {}
    for label, (start, slope, offset) in margins.items():
        check(slope > 0 and start * slope + offset > 0, label)
        out[label] = str(start * slope + offset)
    for r, u, e, exponent in [(32, 29, 26, 19), (11, 8, 5, None)]:
        check(2*u == e + r, "block gain")
        if exponent is not None:
            check(2*e - (r+1) == exponent and e+r+1 == 59, "direct loss")
        else:
            check(3*e - (r+1) == 3 and e+r+1 == 17, "indirect loss")
        check(e + 2*(r+1) == (92 if r == 32 else 29), "second window")
        if r == 32:
            check(3*e - (r+1) == 45, "split cubic height")
    for t in range(1, 513):
        choose_product = comb(6*t, 3*t) * comb(3*t, t)
        check(prim(6*t) != 0 and prim(t)*choose_product % prim(6*t) == 0, ("prime cover", t))
    return {"affine_margins_at_left_endpoint": out, "binary_and_ternary_residues": 96,
            "binomial_covers": 512}


def product_tests():
    count = 0
    for m in range(2, 27):
        for b in range(1, 16):
            for a in range(1, 29):
                if gcd(a, b) != 1:
                    continue
                v = [a + i*b for i in range(m)]
                for z in (v, [gcd(x, 2**7*3**4*5**2*7) for x in v],
                          [x // (factors(x)[0][0] if x > 1 else 1) for x in v]):
                    check(factorial(m-1)*lcm(*z) % prod(z) == 0, "overlap divisibility")
                    count += 1
    return count


def large_squares():
    seen = roots = several = repeats = 0
    for m in range(2, 33):
        for b in range(1, 81):
            tau = prod(e+1 for _, e in factors(b))
            for a in range(1, 85):
                if gcd(a, b) != 1:
                    continue
                seen += 1
                slots = set()
                labels = {}
                anchors = {}
                twins = {}
                v = isqrt(m)
                for i in range(m):
                    u = a + i*b
                    for x in range(1, isqrt(u)+1):
                        t, rem = divmod(u, x*x)
                        if rem:
                            continue
                        anchors.setdefault(t, x)
                        if x <= m:
                            continue
                        roots += 1
                        key = (t, gcd(b, x + anchors[t]))
                        check(key not in labels or labels[key] == i, ("injectivity", m, a, b))
                        labels[key] = i
                        slots.add(i)
                        z = anchors[t]
                        if t > v and x != z:
                            repeats += 1
                            q, r = divmod(x*x - z*z, b)
                            check(not r and 0 < q <= v and t*q < m and t < b, "twin bound")
                            key = (q, x-z)
                            check(key not in twins or twins[key] == i, "twin injection")
                            twins[key] = i
                check(len(slots) <= (a + (m-1)*b)//(m*m)*tau, ("large squares", m, a, b))
                if slots:
                    budget = (a + (m-1)*b)//(m*m) + v*tau
                    budget += sum(prod(e+1 for _, e in factors(q*b)) for q in range(1,v+1))
                    check(len(slots) <= budget, ("twin budget", m, a, b))
                several += int(len(slots) > 1)
    return {"primitive_samples": seen, "large_root_representations": roots,
            "samples_with_multiple_slots": several, "large_cofactor_repeats": repeats}


def full_table(k, limit):
    """Independent sieve of positive k-full numbers, with 1 included."""
    allowed = bytearray([1]) * (limit+1)
    allowed[0] = 0
    prime_candidates = bytearray([1]) * (limit+1)
    for p in range(2, limit + 1):
        if not prime_candidates[p]:
            continue
        for v in range(p*p, limit+1, p):
            prime_candidates[v] = 0
        step = p**k
        for v in range(p, limit+1, p):
            if v % step:
                allowed[v] = 0
    return allowed


def spectrum():
    """Check all starts and steps in fixed boxes, skipping impossible first terms."""
    n_max, d_max, last_m = 6000, 8000, 25
    tested = runs = low = 0
    examples = []
    for k in [2, 3, 4]:
        full = full_table(k, n_max + (last_m-1)*d_max)
        starts = [n for n in range(1, n_max+1) if full[n]]
        for d in range(1, d_max+1):
            q = 2
            while d % q == 0:
                q = next_prime(q)
            active = starts[:]
            for m in range(2, last_m+1):
                active = [x for x in active if full[x + (m-1)*d]]
                if m < 4 or d > window(m)**k:
                    continue
                tested += n_max
                runs += len(active)
                inside = [x for x in active if x + (m-1)*d <= m*m*gcd(x, d)]
                low += len(inside)
                canonical = [a*d for a in range(1, min(m, n_max//d)+1)
                             if full[d] and d % prim(a+m-1)**k == 0]
                least_missing = [a*d for a in range(1, min(q-m, n_max//d)+1) if full[d]]
                check(inside == canonical == least_missing, ("spectrum", k, m, d))
                if k == 2 and d == prim(m)**2 and m <= 6:
                    examples.append({"length": m, "step": d, "starts_through_6000": inside})
    return {"lengths": [4, last_m], "orders": [2, 3, 4], "start_limit": n_max,
            "step_limit": d_max, "tuples_in_window": tested, "runs_found": runs,
            "runs_within_quadratic_cap": low, "examples": examples}


def thresholds():
    """Count consecutive full multiples using valuations outside the primorial."""
    out = []
    for m in [4, 5, 6, 7, 13, 24, 25, 63, 64, 65, 127, 128, 1025, 16383, 16384]:
        p = next_prime(m)
        r = next_prime(p)
        check(prim(2*m) > window(m), ("doubled primorial", m))
        for k in [2, 3, 5]:
            if p > 2**(m//64):
                continue
            check(r <= 2*m, ("second prime", m))
            # At t=p^k, all multipliers < r are allowed and r itself fails.
            for t, stop in [(1, p), (p**k, r)]:
                keys = {p} if t > 1 else set()
                for i in range(1, stop+1):
                    ok = all(v <= m or v in keys or e >= k for v, e in factors(i))
                    check(ok == (i < stop), ("end of run", m, k, i))
            for t in range(1, 257):
                active = all(v <= m or e >= k for v, e in factors(t))
                if t < p**k:
                    check(active == all(v <= m for v, _ in factors(t)), ("smooth", m, k, t))
            if k == 2:
                out.append({"m": m, "next": p, "following": r, "minimum_count": p-m,
                            "new_count": r-m})
    return out


def run():
    return {
        "short": short(), "middle": middle(), "symbolic": finite_difference(),
        "inequalities": analytic(), "products": product_tests(), "large_squares": large_squares(),
        "spectrum": spectrum(), "changes": thresholds()
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="refresh the checked report")
    options = parser.parse_args()
    results = run()
    output = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if options.record:
        REPORT.write_text(output, encoding="utf-8", newline="\n")
    check(output == REPORT.read_text(encoding="utf-8"), "report mismatch")
    print("Matched checks/arithmetic.json")
    print(results["short"]["other_primitive_total"], "nonstandard primitive candidates")
    print(results["middle"]["divisibility_tests"], "reserve divisibility checks")
    print(results["spectrum"]["tuples_in_window"], "bounded progression cases")
