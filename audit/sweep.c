/* Closed, finite search. Every output row refers to a progression whose
   LAST term is at most 2^bits - 1. No assumed bound for untested heights. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;
typedef struct { U cube, r, stop; } Stream;

#ifndef ROOT_BITS
#define ROOT_BITS 21
#endif
#if ROOT_BITS < 6 || ROOT_BITS > 24
#error "ROOT_BITS must be between 6 and 24"
#endif

enum { DIGITS = 11, BINS = 1 << DIGITS };
static const U cutoff[] = {0,0,0,0,36,900,900,44100,44100,44100,44100,5336100,5336100};
static const U span = 11 * UINT64_C(5336100);
static U *values, *buffer;
static size_t capacity;
static U total, sum64, pairs, triples;
static U hits[13];
static int progress;

static void fail(const char *s) {
    fprintf(stderr, "%s\n", s);
    exit(1);
}

static void reserve(size_t n) {
    if (n <= capacity) return;
    if (n > SIZE_MAX / (2 * sizeof(U))) fail("size overflow");
    capacity = n + n / 4 + 256;
    values = (U *)realloc(values, capacity * sizeof(U));
    buffer = (U *)realloc(buffer, capacity * sizeof(U));
    if (!values || !buffer) fail("allocation failed");
}

/* The returned floor square root is at most 2^32 - 1. */
static U root(U v) {
    U l = 0, h = UINT64_C(1) << 32;
    while (h - l > 1) {
        U x = (h + l) / 2;
        if (x * x <= v) l = x;
        else h = x;
    }
    return l;
}

static Stream *make_streams(U limit, size_t *n) {
    U c = 1;
    while (c + 1 <= limit / (c + 1) / (c + 1)) ++c;
    unsigned char *bad = (unsigned char *)calloc((size_t)c + 1, 1);
    Stream *s = (Stream *)malloc((size_t)c * sizeof(Stream));
    if (!bad || !s) fail("allocation failed");
    for (U t = 2; t * t <= c; ++t)
        for (U u = t * t; u <= c; u += t * t) bad[u] = 1;
    *n = 0;
    for (U t = 1; t <= c; ++t) {
        if (bad[t]) continue;
        U cube = t * t * t;
        s[(*n)++] = (Stream){cube, 1, root(limit / cube)};
    }
    free(bad);
    return s;
}

/* The two stable passes sort a prefix of the keys. Insertion sort on the
   entire segment orders the rest. Correctness is checked during the scan. */
static void scatter(const U *src, U *dst, size_t n, U base, int shift) {
    size_t at[BINS] = {0};
    for (size_t i = 0; i < n; ++i) ++at[((src[i] - base) >> shift) & (BINS - 1)];
    size_t pos = 0;
    for (int i = 0; i < BINS; ++i) {
        size_t k = at[i];
        at[i] = pos;
        pos += k;
    }
    for (size_t i = 0; i < n; ++i)
        dst[at[((src[i] - base) >> shift) & (BINS - 1)]++] = src[i];
}

static void order(U *v, size_t n, U lo, U hi) {
    int shift = 0;
    U len = hi - lo;
    while ((len >> (2 * DIGITS)) != 0) { len >>= 1; ++shift; }
    scatter(v, buffer, n, lo, shift);
    scatter(buffer, v, n, lo, shift + DIGITS);
    for (size_t i = 1; i < n; ++i) {
        U x = v[i];
        size_t j = i;
        while (j && v[j-1] > x) { v[j] = v[j-1]; --j; }
        v[j] = x;
    }
}

static size_t lower(size_t l, size_t h, U x) {
    while (l < h) {
        size_t j = l + (h-l)/2;
        if (values[j] < x) l = j+1;
        else h = j;
    }
    return l;
}

static void scan(size_t carried, size_t n) {
    for (size_t i = carried; i < n; ++i) {
        U last = values[i];
        if (i && values[i-1] >= last) fail("ordering or uniqueness failure");
        ++total;
        sum64 += last;  /* unsigned modular addition is intentional */
        for (size_t j = i; j > 0; ) {
            --j;
            U diff = last - values[j];
            if (diff > cutoff[12] || 3 * diff >= last) break;
            ++pairs;
            U x = last - 2 * diff;
            size_t at = lower(0, j, x);
            if (values[at] != x) continue;
            ++triples;
            for (unsigned m = 4; m <= 12 && x > diff; ++m) {
                x -= diff;
                at = lower(0, at, x);
                if (values[at] != x) break;
                if (diff <= cutoff[m]) {
                    ++hits[m];
                    printf("hit %u %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                           m, x, diff, last);
                }
            }
        }
    }
}

int main(int argc, char **argv) {
    unsigned bits = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 24;
    progress = argc > 2;
    if (bits < 1 || bits > 64) fail("expected 1..64 bits");
    U limit = bits == 64 ? UINT64_MAX : (UINT64_C(1) << bits) - 1;
    size_t active, carried = 0;
    Stream *streams = make_streams(limit, &active);
    U stop = root(limit) + 1, width = UINT64_C(1) << ROOT_BITS;
    printf("bits %u\nstreams %zu\n", bits, active);
    reserve((size_t)width * 3);
    for (U first = 0; first < stop; first += width) {
        U end = first + width;
        U lo = first * first, hi = end >= stop ? limit : end * end - 1;
        size_t n = carried, remain = 0;
        for (size_t i = 0; i < active; ++i) {
            Stream s = streams[i];
            while (s.r <= s.stop) {
                U v = s.cube * (s.r * s.r);
                if (v > hi) break;
                if (n == capacity) reserve(n + 1);
                values[n++] = v;
                ++s.r;
            }
            if (s.r <= s.stop) streams[remain++] = s;
        }
        active = remain;
        order(values + carried, n - carried, lo, hi);
        if (n > carried && (values[carried] < lo || values[n-1] > hi))
            fail("value outside block");
        scan(carried, n);
        size_t off = lower(0, n, hi >= span ? hi - span + 1 : 0);
        carried = n - off;
        memmove(values, values + off, carried * sizeof(U));
        if (progress && ((first / width) % 64 == 0 || end >= stop))
            fprintf(stderr, "root %" PRIu64 " of %" PRIu64 ", count %" PRIu64 "\n",
                    (end > stop ? stop : end), stop, total);
    }
    if (active) fail("unexhausted stream");
    printf("total %" PRIu64 "\nsum_mod_2_64 %" PRIu64 "\n", total, sum64);
    printf("pairs %" PRIu64 "\ntriples %" PRIu64 "\n", pairs, triples);
    for (unsigned m = 4; m <= 12; ++m) printf("rows %u %" PRIu64 "\n", m, hits[m]);
    free(streams);
    free(values);
    free(buffer);
    return 0;
}
