/* Complement of the bounded-pair test. One of the middle reduced terms
   must be f*s^3*r^2 with f | rad(g), (s,g)=1, s squarefree and f*s > K.
   A position mask avoids generating two copies when both placements apply. */
#include "four_common.h"

#define SMALL(A) \
 A(5) A(7) A(11) A(13) A(17) A(19) A(23) A(29) A(31) A(37) A(41) A(43) \
 A(47) A(53) A(59) A(61) A(67) A(71) A(73) A(79) A(83) A(89) A(97) A(101) \
 A(103) A(107) A(109) A(113) A(127) A(131) A(137) A(139) A(149) A(151) \
 A(157) A(163) A(167) A(173) A(179) A(181) A(191) A(193) A(197) A(199) \
 A(211) A(223) A(227) A(229) A(233) A(239) A(241) A(251) A(257)

#define SIGN(A) \
 A(3,0) A(5,1) A(7,2) A(11,3) A(13,4) A(17,5) A(19,6) A(23,7) A(29,8) \
 A(31,9) A(37,10) A(41,11) A(43,12) A(47,13) A(53,14) A(59,15) A(61,16) \
 A(67,17) A(71,18) A(73,19) A(79,20) A(83,21) A(89,22) A(97,23) A(101,24)

#define PRIME(p) p,
static const unsigned primes[] = {2,3,SMALL(PRIME)};
enum { BLOCK = 1<<20, SIGN_BITS = 25, TABLE = 1<<SIGN_BITS, LMAX = 324 };
static unsigned char blocked[BLOCK];
static unsigned char qr[102][102], *permits[258];
static U32 *index_table, index_mask;
static U entries, streams, visits, lefts, rights, screened, survivors, checksum;
static U modbase;
static unsigned short jump[LMAX][LMAX+1];
static unsigned char accept[LMAX][LMAX+1];

/* For 0 <= n < 2^99 and q <= 257^2 the folded sum is below 2^64. */
#define REM(n,q) (unsigned)((((U)(n) & (((U)1<<52)-1)) + \
                (U)((n)>>52)*(((U)1<<52)%(q))) % (q))

static U32 sign_small(U32 x) {
    U32 tag = 0;
#define SIGN_S(p,j) tag |= (U32)qr[p][x%(p)]<<(j);
    SIGN(SIGN_S)
    return tag & index_mask;
}

static U32 sign_large(W x) {
    U32 tag = 0;
#define SIGN_L(p,j) tag |= (U32)qr[p][REM(x,p)]<<(j);
    SIGN(SIGN_L)
    return tag & index_mask;
}

/* Table entries include all 257-rough s for which s^3 * 258^2 fits.
   A collision never discards a value. Each lookup uses an exact equality. */
static void make_index(void) {
    U top = icbrt128((X+2*v)/(258*258));
    U32 slots = 1<<12;
    while (slots < TABLE && (U)slots*4 < top) slots *= 2;
    index_table = calloc(slots,sizeof *index_table);
    if (!index_table || top > UINT32_MAX) die("index size");
    index_mask = slots-1;
    for (unsigned p = 3; p <= 101; ++p)
        for (unsigned i = 1; i < p; ++i) qr[p][i*i%p] = 1;
    for (U low = 1; low <= top; low += BLOCK) {
        U high = low + BLOCK - 1;
        if (high > top) high = top;
        memset(blocked,0,(size_t)(high-low+1));
        for (unsigned i = 0; i < sizeof primes / sizeof primes[0]; ++i) {
            U p = primes[i];
            for (U j = (low+p-1)/p*p; j <= high; j += p) blocked[j-low] = 1;
        }
        for (U s = low; s <= high; ++s) if (!blocked[s-low]) {
            if (++entries >= slots) die("full signature table");
            U32 j = sign_small((U32)s);
            while (index_table[j]) j = (j+1)&index_mask;
            index_table[j] = (U32)s;
        }
    }
}

static int full_fast(W n) {
    if (n == 0) return 0;
#define STRIP(p) do { if (!REM(n,p)) { n /= p; \
        if (g%(p) && REM(n,p)) return 0; \
        while (!REM(n,p)) n /= p; } } while(0);
    STRIP(2) STRIP(3) SMALL(STRIP)
    if (n == 1) return 1;
    /* In n = s^3*r^2 with r=1 the table bound need not hold. */
    if (cube(icbrt128(n)) == n) return 1;
    for (U32 j = sign_large(n); index_table[j]; j = (j+1)&index_mask) {
        W c = cube(index_table[j]);
        if (c <= n && n % c == 0 && square(isqrt128(n/c))*c == n) return 1;
    }
    return 0;
}

/* Bit 1 puts n second, bit 2 puts it third. For a prime p >= 5,
   a simple factor in either common neighbour rules out both placements. */
static unsigned allowed(int n, int p) {
    int step = (int)v;
    unsigned a = 3;
    for (int i = -2; i <= 2; ++i) {
        if (i == 0) continue;
        int z = n + i*step;
        if (z%p == 0 && z%(p*p) != 0)
            a &= i == 2 ? 2 : (i == -2 ? 1 : 0);
    }
    return a;
}

static void init_masks(void) {
    for (unsigned j = 2; j < sizeof primes / sizeof primes[0]; ++j) {
        unsigned p = primes[j];
        permits[p] = malloc(p*p);
        if (!permits[p]) die("mask allocation");
        for (unsigned i = 0; i < p*p; ++i)
            permits[p][i] = (unsigned char)allowed((int)i,(int)p);
    }
    /* Require coprimality to v. If 3 does not divide gv then exactly one
       of the two middle terms must be a multiple of nine. */
    modbase = 9;
    for (unsigned p = 2; p <= v; ++p)
        if (v%p == 0 && gcd64(modbase,p) == 1) modbase *= p;
    if (modbase > LMAX) die("wheel size");
    for (U c = 0; c < modbase; ++c) {
        unsigned next = (unsigned)modbase;
        for (U r = modbase; r > 0; --r) {
            unsigned a = 0;
            if (gcd64(c*r,v) == 1) {
                U n = c*r*r % 9;
                a = 3;
                if (v%3 && g%3 && n) {
                    a = 0;
                    if ((n+v)%9 == 0) a |= 1;
                    if (n == v%9) a |= 2;
                }
            }
            if (a) next = (unsigned)r;
            accept[c][r] = (unsigned char)a;
            jump[c][r-1] = (unsigned short)next;
        }
        jump[c][modbase] = (unsigned short)modbase;
    }
}

static inline void test(W n, unsigned mask) {
    if (n <= v || n >= X+v) return;
    if (n <= 2*v) mask &= 1;
    if (n >= X) mask &= 2;
    if (!mask) return;
    ++visits;
    lefts += mask&1; rights += mask>>1;
    checksum += (U)n * mask;
#define SCREEN(p) if (!(mask &= permits[p][REM(n,((p)*(p)))])) return;
    SMALL(SCREEN)
    ++screened;
    if (!full_fast(n-v) || !full_fast(n+v)) return;
    ++survivors;
    if ((mask&1) && full_fast(n+2*v)) found(n);
    if ((mask&2) && full_fast(n-2*v)) found(n-v);
}

static void stream(U f, U s) {
    W c = f*cube(s);
    U stop = isqrt128((X+v-1)/c);
    U cl = (U)(c%modbase);
    ++streams;
    for (U base = 0; base < stop; base += modbase) {
        for (U r = jump[cl][0]; r <= modbase; ) {
            U root = base+r;
            if (root > stop) break;
            if (accept[cl][r]) test(c*square(root),accept[cl][r]);
            if (r == modbase) break;
            r = jump[cl][r];
        }
    }
}

/* All s with no squared prime divisor, coprime to gv. */
static void long_search(unsigned f, U first, U last) {
    U high_s = icbrt128((X+v-1)/f);
    if (high_s > last) high_s = last;
    U low_s = 1 + K/f;
    if (low_s < first) low_s = first;
    for (U low = low_s; low <= high_s; low += BLOCK) {
        U high = low + BLOCK - 1;
        if (high > high_s) high = high_s;
        memset(blocked,0,(size_t)(high-low+1));
        for (U i = 2; i*i <= high; ++i) {
            U z = i*i;
            for (U j = (low+z-1)/z*z; j <= high; j += z) blocked[j-low] = 1;
        }
        for (U i = 2; i <= d; ++i) if (d%i == 0)
            for (U j = (low+i-1)/i*i; j <= high; j += i) blocked[j-low] = 1;
        for (U s = low; s <= high; ++s)
            if (!blocked[s-low]) stream(f,s);
    }
}

static void controls(void) {
    for (U x = 1; x <= 4000; ++x)
        if (full_slow(x) != full_fast(x)) die("dense control");
    U32 z = 71839;
    for (unsigned i = 0; i < 5000; ++i) {
        z = 1664525u*z+1013904223u;
        W a = ((W)z<<66) + ((W)(z*93u)<<34) + z;
        W n = 1 + a%(X-1);
#define CHECK_REM(p) if (REM(n,((p)*(p))) != n%((p)*(p))) die("remainder");
        SMALL(CHECK_REM)
        U s = 1 + (z % icbrt128(n));
        U t = 1 + (z % isqrt128(n/cube(s)));
        if (!full_fast(cube(s)*square(t)) || !full_fast(cube(icbrt128(n))))
            die("constructed control");
    }
}

int main(int argc, char **argv) {
    setup(argc,argv);
    U first = 1, last = UINT64_MAX;
    if (argc == 7) {
        first = strtoull(argv[5],NULL,10); last = strtoull(argv[6],NULL,10);
        if (!first || first > last) die("invalid segment");
    } else if (argc != 5) die("expected d g h K [first_s last_s]");
    init_masks();
    make_index();
    controls();
    for (unsigned f = 1; f <= 6; ++f)
        if (g%f == 0 && 6%f == 0 && gcd64(f,v) == 1) long_search(f,first,last);
    printf("tail %u %u %u %u %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 "\n",
           d,g,h,K,entries,streams,visits,lefts,rights,checksum,screened,survivors,hits);
    if (argc == 7) printf("segment %" PRIu64 " %" PRIu64 "\n",first,last);
    free(index_table);
    for (unsigned j = 2; j < sizeof primes / sizeof primes[0]; ++j) free(permits[primes[j]]);
    return 0;
}
