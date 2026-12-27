/* The two squarefree coefficients of the middle terms are at most K.
   Search by continued fractions. Every calculation is in integers apart
   from estimates of roots, which are corrected in both directions. */
#include "four_common.h"

typedef struct {
    U mask;
    unsigned a, smallfree, key;
} Entry;
static Entry *entry;
static unsigned char *bad;
static U pairs, convergents, equations, rows, sumA, sumB;

/* Split into residue classes at 2 and the odd primes of v. */
static const unsigned primes[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73};
static int qr[74][74];

static int ordered(const void *xx, const void *yy) {
    const Entry *a = xx, *b = yy;
    if (a->key != b->key) return (int)a->key - (int)b->key;
    return (int)a->a - (int)b->a;
}

static unsigned init(void) {
    unsigned n = 0;
    bad = calloc(K + 1, 1);
    entry = calloc(K + 1, sizeof *entry);
    if (!bad || !entry) die("allocation");
    for (unsigned i = 2; i * i <= K; ++i)
        for (unsigned j = i*i; j <= K; j += i*i) bad[j] = 1;
    for (unsigned i = 0; i < sizeof primes / sizeof primes[0]; ++i) {
        unsigned p = primes[i];
        for (unsigned j = 1; j < p; ++j) qr[p][j*j%p] = 1;
    }
    for (unsigned a = 1; a <= K; ++a) {
        if (bad[a] || gcd64(a,v) != 1) continue;
        unsigned key = v%2 ? 0 : a%8;
        U mask = 0;
        unsigned smallfree = a;
        for (unsigned i = 0; i < sizeof primes / sizeof primes[0]; ++i) {
            unsigned p = primes[i], r = a%p;
            if (p != 2 && v%p == 0) key = 2*key + qr[p][r];
            if (!r) smallfree /= p;
            /* As B in B s^2 - A t^2 = v, record the forbidden events
               for a divisible A and for an arbitrary A, respectively. */
            if (!r || !qr[p][(v%p)*r%p]) mask |= (U)1 << (2*i);
            if (!r) mask |= (U)1 << (2*i+1);
        }
        entry[n++] = (Entry){mask, a, smallfree, key};
    }
    qsort(entry, n, sizeof *entry, ordered);
    free(bad);
    return n;
}

static void candidate(U A, U B, U t, U s) {
    if (t == 0 || s == 0 || t > ((U)1<<49) || s > ((U)1<<49)) return;
    if (t % (A / gcd64(A,g)) || s % (B / gcd64(B,g))) return;
    W x = A*square(t);
    if (x <= v || x >= X || x + v != B*square(s)) return;
    if (gcd64((U)(x%v), v) != 1) return;
    ++equations;
    if (full_row(x)) { ++rows; found(x); }
}

/* For D < v^2 use the entire unimodular basis. If q <= t < next,
   |c| < 1 + v/(2 sqrt(D)) <= v+1 and |b| <= 3v+4. */
static void short_basis(U A, U B, U p, U q, U pp, U qq, U next, U limit) {
    int C = (int)v+1, M = (int)(3*v+4);
    for (int c = -C; c <= C; ++c)
        for (int b = -M; b <= M; ++b) {
            I t = (I)b*q + (I)c*qq;
            if (t < (I)q || t >= (I)next || t > (I)limit) continue;
            I s = (I)b*p + (I)c*pp;
            if (s > 0 && s <= ((I)1<<49)) candidate(A,B,(U)t,(U)s);
        }
}

static void process(U A, U B, U limit) {
    ++pairs;
    sumA += A; sumB += B;
    U D = A*B;
    if (D == 1) {
        for (U t = 1; t <= v; ++t)
            for (U s = t+1; s <= v; ++s) candidate(A,B,t,s);
        return;
    }
    U m = isqrt128(D);
    if (m*m == D) die("noncoprime coefficients");
    U P = 0, Q = B, prevp = 0, prevq = 1, p = 1, q = 0;
    for (;;) {
        U k = (m+P)/Q;
        W nextq = (W)k*q+prevq;
        if (D < v*v && q) short_basis(A,B,p,q,prevp,prevq,(U)nextq,limit);
        if (nextq > limit) break;
        W nextp = (W)k*p+prevp;
        if (nextp > ((W)1<<50)) die("numerator size");
        prevp = p; prevq = q; q = (U)nextq; p = (U)nextp;
        ++convergents;
        if (D >= v*v && p && B*square(p) == A*square(q)+v) candidate(A,B,q,p);
        P = k*Q-P;
        Q = (D-P*P)/Q;
    }
}

int main(int argc, char **argv) {
    setup(argc,argv);
    if (argc != 5) die("expected d g h K");
    unsigned n = init(), left[128] = {0}, right[128] = {0};
    for (unsigned i = 0; i < n; ++i) {
        unsigned k = entry[i].key;
        if (k >= 128) die("class count");
        if (!right[k]) left[k] = i;
        right[k] = i+1;
    }
    for (unsigned i = 0; i < n; ++i) {
        unsigned A = entry[i].a;
        U limit = isqrt128((X-1)/A);
        unsigned key = v%2 ? 0 : (A+v)%8;
        U mask = 0;
        for (unsigned z = 0; z < sizeof primes / sizeof primes[0]; ++z) {
            unsigned p = primes[z], r = A%p;
            if (p != 2 && v%p == 0) key = 2*key + qr[p][r];
            if (!r) mask |= (U)1 << (2*z);
            if (!r || !qr[p][(p-v%p)*r%p]) mask |= (U)1 << (2*z+1);
        }
        int need3 = g%3 && v%3 && (A+v)%3;
        for (unsigned j = left[key]; j < right[key]; ++j) {
            if (entry[j].mask & mask) continue;
            unsigned B = entry[j].a;
            if (need3 && B%3 != v%3) continue;
            if (gcd64(entry[i].smallfree, entry[j].smallfree) != 1) continue;
            process(A,B,limit);
        }
    }
    printf("cf %u %u %u %u %u %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           d,g,h,K,n,pairs,sumA,sumB,convergents,equations,hits);
    free(entry);
    return rows != hits;
}
