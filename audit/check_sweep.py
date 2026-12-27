"""Recount the powerful integers, verify the published ledger and optionally rerun the scan."""

from argparse import ArgumentParser
from bisect import bisect_left
from math import isqrt, prod
from pathlib import Path
import subprocess

RECORD = Path(__file__).resolve().parents[1] / "checks" / "sweep64.txt"
MASK = 2**64 - 1
PRIMES = (2, 3, 5, 7, 11, 13)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def bound(m):
    return prod(p*p for p in PRIMES if p <= m)


def recount(limit):
    """An inclusion-exclusion count, without generating the stream of values."""
    h = 1
    while h**3 <= limit:
        h *= 2
    l = h // 2
    while l + 1 < h:
        mid = (l+h)//2
        if mid**3 <= limit:
            l = mid
        else:
            h = mid
    check(l**3 <= limit < (l+1)**3, "cube root")
    mu = [1] * (isqrt(l)+1)
    prime = bytearray([1]) * len(mu)
    for p in range(2, len(mu)):
        if prime[p]:
            for i in range(p, len(mu), p):
                prime[i] = 0
                mu[i] = -mu[i]
            for i in range(p*p, len(mu), p*p):
                mu[i] = 0
    streams = count = total = 0
    for i in range(1, len(mu)):
        sign = mu[i]
        if not sign:
            continue
        streams += sign * (l // (i*i))
        for s in range(i*i, l+1, i*i):
            c = s**3
            r = isqrt(limit // c)
            count += sign * r
            total += sign * c * r * (r+1) * (2*r+1) // 6
    return streams, count, total & MASK


def decode(text):
    data, hits, counts = {}, [], {}
    for line in text.splitlines():
        key, *entry = line.split()
        if key == "hit":
            check(len(entry) == 4, key)
            hits.append(tuple(map(int, entry)))
        elif key == "rows":
            m, n = map(int, entry)
            check(m not in counts, "duplicate count")
            counts[m] = n
        else:
            check(key not in data and len(entry) == 1, key)
            data[key] = int(entry[0])
    check(set(data) == {"bits", "streams", "total", "sum_mod_2_64", "pairs", "triples"}, "fields")
    check(counts == {m: sum(row[0] == m for row in hits) for m in range(4, 13)}, "hit counts")
    check(len(hits) == len(set(hits)), "duplicate hits")
    return data, sorted(hits)


def direct(bits):
    """Independent dense prime sieve and membership lookup on small test intervals."""
    limit = 2**bits-1
    ok = bytearray([1]) * (limit+1)
    sieve = bytearray([1]) * (limit+1)
    ok[0] = 0
    for p in range(2, limit+1):
        if not sieve[p]:
            continue
        for j in range(2*p, limit+1, p):
            sieve[j] = 0
        for j in range(p, limit+1, p):
            if (j//p) % p != 0:
                ok[j] = 0
    seq = [x for x in range(1, limit+1) if ok[x]]
    pairs = triples = 0
    hits = []
    caps = [bound(m) for m in range(13)]
    for i, last in enumerate(seq):
        start = max(last - caps[12], (2*last)//3+1)
        left = bisect_left(seq, start)
        pairs += i - left
        for second in seq[left:i]:
            d = last - second
            if not ok[last-2*d]:
                continue
            triples += 1
            for m in range(4, 13):
                n = last-(m-1)*d
                if n <= 0 or not ok[n]:
                    break
                if d <= caps[m]:
                    hits.append((m, n, d, last))
    streams, count, total = recount(limit)
    check(len(seq) == count and sum(seq) & MASK == total, "control totals")
    return dict(bits=bits, streams=streams, total=count, sum_mod_2_64=total,
                pairs=pairs, triples=triples), sorted(hits)


def execute(program, bits):
    return subprocess.run([str(program.resolve()), str(bits)], check=True,
                          text=True, encoding="ascii", stdout=subprocess.PIPE).stdout


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=Path, help="also compare the executable with a dense sieve")
    parser.add_argument("--full", action="store_true", help="also regenerate the full 64-bit scan")
    args = parser.parse_args()
    if args.full and not args.program:
        parser.error("--full needs --program")
    if args.program:
        for bits in (1, 3, 8, 12, 16, 19, 21):
            check(decode(execute(args.program, bits)) == direct(bits), ("control", bits))
        print("Matched independent prime sieve at seven limits")
    text = RECORD.read_text(encoding="ascii")
    data, hits = decode(text)
    check(data["bits"] == 64, "published limit")
    check(recount(MASK) == (data["streams"], data["total"], data["sum_mod_2_64"]), "64-bit totals")
    examples = []
    for m in range(4, 13):
        p = next(t for t in PRIMES if t > m)
        for u in range(1, p-m+1):
            d = bound(m)
            examples.append((m, u*d, d, (u+m-1)*d))
    check(hits == examples, "recorded progressions")
    print("Matched inclusion-exclusion totals and", len(hits), "recorded progressions")
    if args.full:
        check(execute(args.program, 64) == text, "complete scan")
        print("Reproduced the full 64-bit ledger")


if __name__ == "__main__":
    main()
