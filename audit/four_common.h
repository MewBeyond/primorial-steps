/* Four consecutive powerful terms in primitive coordinates.
   x is the reduced second term. Test v < x < 2^h and gcd(x,v)=1.
   This program uses an unsigned 128-bit integer type. */
#ifndef FOUR_COMMON_H
#define FOUR_COMMON_H

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;
typedef unsigned __int128 W;
typedef __int128 I;
typedef uint32_t U32;

static unsigned d, g, v, h, K;
static W X;
static U hits;

static void die(const char *s) {
    fprintf(stderr, "Error %s\n", s);
    exit(1);
}

static unsigned read_num(const char *s) {
    char *tail;
    unsigned long x = strtoul(s, &tail, 10);
    if (*s == '\0' || *tail != '\0' || x > (1u << 24)) die("invalid argument");
    return (unsigned)x;
}

static U gcd64(U x, U y) {
    while (y != 0) { U r = x % y; x = y; y = r; }
    return x;
}

static void setup(int argc, char **argv) {
    if (argc < 5) die("expected d g h K");
    d = read_num(argv[1]); g = read_num(argv[2]);
    h = read_num(argv[3]); K = read_num(argv[4]);
    if (d < 1 || d > 36 || g < 1 || d % g || h < 7 || h > 98 || K < 1 || K > 1048576)
        die("parameters out of range");
    if (g != 1 && g != 4 && g != 8 && g != 9 && g != 16 && g != 32 && g != 36)
        die("unsupported common factor");
    X = (W)1 << h; v = d / g;
}

static void print128(W x) {
    if (x >= 10) print128(x / 10);
    putchar('0' + (int)(x % 10));
}

static inline W square(U x) { return (W)x * x; }
static inline W cube(U x) { return (W)x * x * x; }

/* Floating point supplies only an initial guess. Both bounds are corrected. */
static U isqrt128(W n) {
    U r = (U)sqrt((double)n);
    while (square(r) > n) --r;
    while (square(r + 1) <= n) ++r;
    return r;
}

static U icbrt128(W n) {
    U r = (U)cbrt((double)n);
    while (cube(r) > n) --r;
    while (cube(r + 1) <= n) ++r;
    return r;
}

/* term is reduced. Powers at the primes of g are unrestricted.
   After trial division five remaining prime factors are impossible. */
static int full_slow(W n) {
    if (!n) return 0;
    for (U p = 2; p <= 1u << 20 && (W)p*p <= n; p += 1 + (p & 1)) {
        if (n % p) continue;
        n /= p;
        if (g % p && n % p) return 0;
        while (n % p == 0) n /= p;
    }
    if (n <= 3 && g % (U)n == 0) return 1;
    return square(isqrt128(n)) == n || cube(icbrt128(n)) == n;
}

static int full_row(W x) {
    if (x <= v || x >= X || gcd64((U)(x % v), v) != 1) return 0;
    return full_slow(x) && full_slow(x+v) && full_slow(x-v) && full_slow(x+2*v);
}

static void found(W x) {
    if (!full_row(x)) die("reported row fails trial division");
    ++hits;
    printf("hit %u %u ", d, g); print128(x);
    putchar(' '); print128((x-v)*g); putchar('\n');
    fflush(stdout);
}

#endif
