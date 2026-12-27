/* Independent check of the four-term ranges, with a different pair of terms.
   The variables are the first reduced term z, reduced step w and common g.
   D = j*w is the gap from the first term to the other selected term.
   Build with a C11 compiler supporting 128-bit integers.
*/
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t Word;
typedef unsigned __int128 Big;
typedef uint32_t Small;
typedef int64_t Signed;
static Word step, g, w, height, cut, j, D;
static Big ceiling;
static Word examined, steps, small, solutions, hit_count;

static void stop(const char *msg) {
    fprintf(stderr, "Stopped at %s\n",msg);
    exit(1);
}
static Word common(Word a, Word b) {
    while (a) { Word tmp = b%a; b = a; a = tmp; }
    return b;
}
static Big sq(Word t) { return (Big)t*t; }
static Big third(Word t) { return sq(t)*t; }
static Word floor_root(Big n) {
    Word r = (Word)sqrt((double)n);
    for (; sq(r+1) <= n; ++r) {}
    for (; sq(r) > n; --r) {}
    return r;
}
static Word floor_third(Big n) {
    Word l = 0, r = (Word)1 << 36;
    while (r > l+1) {
        Word m = l+(r-l)/2;
        if (third(m) > n) r = m;
        else l = m;
    }
    return l;
}
static void decimal(Big v) {
    char b[48]; int l = 0;
    do { b[l++] = (char)('0'+v%10); v /= 10; } while(v);
    while (l) putchar(b[--l]);
}
static unsigned *pr;
static unsigned npr;

static void sieve(void) {
    enum { LIMIT = 1048576 };
    unsigned char *composite = calloc(LIMIT+1,1);
    pr = calloc(LIMIT,sizeof *pr);
    if (!composite || !pr) stop("sieve allocation");
    for (Word i = 2; i <= LIMIT; ++i) {
        if (composite[i]) continue;
        pr[npr++] = (unsigned)i;
        for (Word x = i*i; x <= LIMIT; x += i) composite[x] = 1;
    }
    free(composite);
    if (npr != 82025) stop("prime count");
}

/* Test the original, unscaled number. For supported parameters each is
   less than 2^100, so five factors above the sieve bound cannot remain. */
static int powerful(Big n) {
    if (!n || n >> 100) stop("final operand");
    for (unsigned i = 0; i < npr; ++i) {
        Word p = pr[i];
        if (n == 1) return 1;
        if (n < p*p) return 0;
        if (n%p) continue;
        if (n%(p*p)) return 0;
        do { n /= p; } while (n%p == 0);
    }
    return sq(floor_root(n)) == n || third(floor_third(n)) == n;
}
static void final_test(Big z) {
    if (!z || z+w >= ceiling || common((Word)(z%w),w) != 1) return;
    for (Word i = 0; i <= 3; ++i) if (!powerful(g*(z+i*w))) return;
    ++hit_count;
    printf("hit %" PRIu64 " %" PRIu64 " ",step,g); decimal(z); putchar(' ');
    decimal(g*z); putchar('\n'); fflush(stdout);
}

/* In the upper/lower basis for B*u^2 - A*t^2 the two diagonal values
   are R and -S. The mixed product is T and R*S + T^2 = A*B.
   Keep the denominator of each ray and its form coefficients only. */
static void equation(Word A, Word B, Word t) {
    if (!t || t% (A/common(A,g))) return;
    Big z = A*sq(t);
    if ((z+D)%B) stop("form value");
    Word s = floor_root((z+D)/B);
    if (B*sq(s) != z+D) stop("missing square");
    if (s%(B/common(B,g)) || common(t,s) != 1) return;
    ++solutions;
    final_test(z);
}

static void rays(Word A, Word B, Word max_t) {
    ++examined;
    Signed M = (Signed)(A*B), delta = (Signed)D;
    if (M == 1) {
        for (Word t = 1; t <= D && t <= max_t; ++t)
            if (sq(floor_root(t*t+D)) == t*t+D) equation(A,B,t);
        return;
    }
    Signed h = (Signed)floor_root((Big)M);
    if (h*h == M) stop("square discriminant");
    Signed R = (Signed)B, S = (Signed)A, T = 0;
    Word u = 0, l = 1;
    while (u <= max_t) {
        ++steps;
        if (R == delta && u) equation(A,B,u);
        Signed k = (h-T)/R;
        if ((Big)k*u+l > max_t) break;
        l += (Word)k*u;
        T += k*R;
        S = (M-T*T)/R;
        Signed m = (h+T)/S;
        if (m <= 0) stop("empty interval");
        if (M < delta*delta) {
            /* No interior lattice point is needed at M >= delta^2.
               Here use a <= 2 sqrt(delta) in the removed cone. */
            ++small;
            for (Signed a = 1; a*a <= 4*delta; ++a)
                for (Signed b = 1; b < m*a; ++b) {
                    if (R*a*a+2*T*a*b-S*b*b != delta) continue;
                    Big t = (Big)a*u+(Big)b*l;
                    if (t <= max_t) equation(A,B,(Word)t);
                }
        }
        if ((Big)m*l+u > max_t) break;
        u += (Word)m*l;
        T -= m*S;
        R = (M-T*T)/S;
    }
}


typedef struct {
    unsigned b, rough;
    Word local;
} Label;
static unsigned char symbol[110][110];
static unsigned odd[6], no;
static unsigned branch(unsigned a, int upper) {
    unsigned c = D%2 ? 0 : (a+(upper?0:(unsigned)D))&7;
    for (unsigned k = 0; k < no; ++k) {
        unsigned p = odd[k];
        c = c+c+symbol[p][a%p];
    }
    return c;
}

/* At p | A, B*s^2 = D mod p. At p | B, A*t^2 = -D mod p. */
static Label label(unsigned a, int upper) {
    Label L = {a,a,0};
    for (int i = 0; i < 24; ++i) {
        unsigned p = pr[i], x = a%p;
        unsigned target = (unsigned)D%p;
        if (!upper) target = (p-target)%p;
        if (!x) {
            L.local |= (Word)3 << (2*i);
            L.rough /= p;
        } else if (!symbol[p][x*target%p]) {
            L.local |= (Word)1 << (2*i+upper);
        }
    }
    return L;
}

static void pairs(void) {
    static Word start[129], offset[128];
    for (unsigned i = 0; pr[i] <= 108; ++i) {
        unsigned p = pr[i];
        for (unsigned y = 0; y < p; ++y) symbol[p][y*y%p] = 1;
        if (p > 2 && D%p == 0) odd[no++] = p;
    }
    unsigned char *bad = calloc(cut+1,1);
    Label *bucket = calloc(cut+1,sizeof *bucket);
    if (!bad || !bucket) stop("pair storage");
    for (unsigned i = 0; pr[i] <= cut; ++i) {
        Word p = pr[i];
        Word mult = D%p == 0 ? p : p*p;
        for (Word x = mult; x <= cut; x += mult) bad[x] = 1;
    }
    for (unsigned b = 1; b <= cut; ++b) if (!bad[b]) ++start[1+branch(b,1)];
    for (int i = 0; i < 128; ++i) start[i+1] += start[i];
    for (unsigned b = 1; b <= cut; ++b) if (!bad[b]) {
        unsigned c = branch(b,1);
        bucket[start[c]+offset[c]++] = label(b,1);
    }
    for (unsigned a = 1; a <= cut; ++a) {
        if (bad[a]) continue;
        unsigned c = branch(a,0);
        Label L = label(a,0);
        Word top = floor_root((ceiling-w-1)/a);
        for (Word i = start[c]; i < start[c+1]; ++i) {
            Label U = bucket[i];
            if (U.local & L.local) continue;
            if (common(U.rough,L.rough) == 1) rays(a,U.b,top);
        }
    }
    printf("rays %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           step,g,height,cut,examined,steps,small,solutions,hit_count);
    free(bucket); free(bad);
}

/* A second complement test. Represent the selected value as
   A*(A/gcd(A,g))^2 * b^2, sieving A itself. A fingerprint can only
   reject a term. A positive result still needs ordinary trial division. */
#define REDUCE(z,m) ((unsigned)(( ((Word)(z)&8589934591ULL) \
 + (((Word)((z)>>33))&8589934591ULL)*(((Word)1<<33)%(m)) \
 + (Word)((z)>>66)*(Word)(((Big)1<<66)%(m)) )%(m)))

#define SIG1(F) \
    F(3,0) F(5,1) F(7,2) F(11,3) F(13,4) F(17,5) \
    F(19,6) F(23,7) F(29,8) F(31,9) F(37,10) F(41,11) \
    F(43,12) F(47,13) F(53,14) F(59,15) F(61,16) F(67,17) \
    F(71,18) F(73,19) F(79,20) F(83,21) F(89,22) F(97,23) \
    F(101,24) F(103,25) F(107,26) F(109,27)
#define SIG2(F) \
    F(113,0) F(127,1) F(131,2) F(137,3) F(139,4) F(149,5) \
    F(151,6) F(157,7) F(163,8) F(167,9) F(173,10) F(179,11) \
    F(181,12) F(191,13) F(193,14) F(197,15) F(199,16) F(211,17) \
    F(223,18) F(227,19) F(229,20) F(233,21) F(239,22) F(241,23) \
    F(251,24) F(257,25) F(263,26) F(269,27)
#define EARLY(F) \
    F(5) F(7) F(11) F(13) F(17) F(19) \
    F(23) F(29) F(31) F(37) F(41) F(43) \
    F(47) F(53) F(59) F(61) F(67) F(71) \
    F(73) F(79) F(83) F(89) F(97)

enum { CHUNK=524288, MAP_BYTES=1<<25, PERIOD=325 };
static unsigned char sieve_bits[CHUNK], letters[270][270], *mark[2], *reject[100];
static Word rough_count, coefficients, placements, passing, potential, digest;
static unsigned count[PERIOD], period;

typedef struct { unsigned short b; unsigned first, last; } Class;
static Class classes[PERIOD][PERIOD];

static void fingerprints(void) {
    Word top = floor_third((ceiling+2*w-1)/72900);
    for (unsigned i = 1; pr[i] <= 269; ++i) {
        unsigned p = pr[i];
        /* Compute the two signs by repeated squaring, with an independent
           comparison to residue enumeration. */
        for (unsigned x = 1; x < p; ++x) {
            unsigned a = 1;
            for (unsigned k = 0; k < (p-1)/2; ++k) a = a*x%p;
            letters[p][x] = (unsigned char)(a != 1);
        }
        unsigned neg = 0;
        for (unsigned x = 1; x < p; ++x) {
            if (letters[p][x*x%p]) stop("symbol");
            neg += letters[p][x];
        }
        if (2*neg != p-1) stop("balance");
    }
    for (unsigned i = 0; i < 2; ++i) {
        mark[i] = calloc(MAP_BYTES,1);
        if (!mark[i]) stop("character map");
    }
    for (Word l = 1; l <= top; l += CHUNK) {
        Word r = l + CHUNK;
        if (r > top+1) r = top+1;
        memset(sieve_bits,1,r-l);
        for (unsigned i = 0; pr[i] <= 269; ++i) {
            Word p = pr[i];
            for (Word m = p*((l-1)/p+1); m < r; m += p) sieve_bits[m-l] = 0;
        }
        for (Word x = l; x < r; ++x) if (sieve_bits[x-l]) {
            ++rough_count;
            unsigned t = 0;
#define BIT(p,i) t |= (unsigned)letters[p][x%p]<<i;
            SIG1(BIT)
            mark[0][t/8] |= (unsigned char)(1u << (t&7));
            t = 0;
            SIG2(BIT)
            mark[1][t/8] |= (unsigned char)(1u << (t&7));
        }
    }
}

static int possible(Big n) {
    if (!n) return 0;
#define STRIP_FACTOR(p,i) if (!REDUCE(n,p)) { \
    if (g%p && REDUCE(n,((p)*(p)))) return 0; \
    do { n /= p; } while(!REDUCE(n,p)); }
    STRIP_FACTOR(2,0)
    SIG1(STRIP_FACTOR)
    SIG2(STRIP_FACTOR)
    if (n == 1) return 1;
    /* Cubes prime to 21 are congruent to 1 or -1 modulo both 7 and 9. */
    unsigned m = REDUCE(n,63);
    if ((m%7 == 1 || m%7 == 6) && (m%9 == 1 || m%9 == 8))
        if (third(floor_third(n)) == n) return 1;
    unsigned k = 0;
#define READ(p,i) k |= (unsigned)letters[p][REDUCE(n,p)]<<i;
    SIG1(READ)
    if (!(mark[0][k/8] & (1u<<(k&7)))) return 0;
    k = 0;
    SIG2(READ)
    return (mark[1][k/8] & (1u<<(k&7))) != 0;
}

static void classes_init(void) {
    period = (unsigned)(9*w/common(9,w));
    if (period >= PERIOD) stop("period");
    for (Word c = 0; c < period; ++c)
        for (Word b = 1; b <= period; ++b) {
            Word n = c*b*b;
            if (common(n,D) != 1) continue;
            unsigned first = 1, last = 1;
            if (g%3 && w%3) {
                first = (n+w)%9 == 0 || (n+2*w)%9 == 0;
                last = n%9 == w%9 || n%9 == 2*w%9;
            }
            if (first || last)
                classes[c][count[c]++] = (Class){(unsigned short)b, first, last};
        }
    for (unsigned i = 2; pr[i] <= 97; ++i) {
        unsigned p = pr[i];
        reject[p] = calloc(p*p,1);
        if (!reject[p]) stop("local table");
        for (Word x = 0; x < p*p; ++x) for (Word k = 0; k <= 3; ++k) {
            Word t = x+k*w;
            if (t%p == 0 && t%(p*p)) reject[p][x] = 1;
        }
    }
}


static inline void row(Big z, unsigned position) {
    if (!z || z+w >= ceiling) return;
    ++placements;
    digest += (Word)z;
#define EARLY_CHECK(p) if (reject[p][REDUCE(z,((p)*(p)))]) return;
    EARLY(EARLY_CHECK)
    ++passing;
    for (unsigned r = 0; r < 4; ++r)
        if (position != r && !possible(z+r*w)) return;
    ++potential;
    final_test(z);
}

static void all_roots(Word A) {
    Word c = A/common(g,A);
    Big mult = A*sq(c);
    if (mult >= ceiling+2*w) return;
    ++coefficients;
    unsigned k = (unsigned)(mult%period);
    Word top = floor_root((ceiling+2*w-1)/mult);
    for (Word low = 0; low < top; low += period) {
        for (unsigned i = 0; i < count[k]; ++i) {
            Class h = classes[k][i];
            Word root = low+h.b;
            if (root > top) break;
            Big n = mult*sq(root);
            if (h.first) row(n,0);
            if (h.last && n > D) row(n-D,(unsigned)j);
        }
    }
}

/* Use the prime sieve once more, now with steps p^2 or p. */
static void outside(Word first, Word last) {
    classes_init();
    fingerprints();
    for (Word x = 1; x < 5000; ++x)
        if (powerful(x*g) && !possible(x)) stop("positive control");
    for (Word x = 1; x < 20000; ++x) {
        Word s = x*4893893 % floor_third(ceiling)+1;
        Word b = x*67 % floor_root(ceiling/third(s))+1;
        Big n = third(s)*sq(b);
        if (!possible(n)) stop("rough control");
#define VERIFY_FOLD(p) if (REDUCE(n,((p)*(p))) != n%((p)*(p))) stop("digit fold");
        EARLY(VERIFY_FOLD)
    }
    Word limit = floor_third(g*g*(ceiling+2*w-1));
    if (first < cut+1) first = cut+1;
    if (last > limit) last = limit;
    for (Word l = first; l <= last; l += CHUNK) {
        Word r = l+CHUNK;
        if (r > last+1) r = last+1;
        memset(sieve_bits,1,r-l);
        for (unsigned i = 0; pr[i] <= D || sq(pr[i]) < r; ++i) {
            Word p = pr[i], inc = D%p ? p*p : p;
            for (Word m = (1+(l-1)/inc)*inc; m < r; m += inc) sieve_bits[m-l] = 0;
        }
        for (Word a = l; a < r; ++a) if (sieve_bits[a-l]) all_roots(a);
    }
    printf("outer %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
           " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           step,g,height,cut,rough_count,coefficients,placements,digest,passing,potential,hit_count);
    for (int i = 0; i < 2; ++i) free(mark[i]);
    for (unsigned i = 2; pr[i] <= 97; ++i) free(reject[pr[i]]);
}


int main(int argc, char **argv) {
    if (argc != 6 && argc != 8) stop("expected rays or outer followed by d g H cutoff");
    step = strtoull(argv[2],0,10); g = strtoull(argv[3],0,10);
    height = strtoull(argv[4],0,10); cut = strtoull(argv[5],0,10);
    if (!g || step%g || step == 0 || step > 36 || height < 8 || height > 98 ||
        cut < 1 || cut > 524288) stop("bounds");
    w = step/g; j = g%3 ? 3 : 1; D = j*w;
    ceiling = (Big)1<<height;
    if ((ceiling+2*w)*g >= ((Big)1<<100)) stop("scale");
    sieve();
    if (!strcmp(argv[1],"rays")) pairs();
    else if (!strcmp(argv[1],"outer")) {
        Word lo = 1, hi = UINT64_MAX;
        if (argc == 8) {
            lo = strtoull(argv[6],0,10);
            hi = strtoull(argv[7],0,10);
            if (!lo || lo > hi) stop("range");
        }
        outside(lo,hi);
        if (argc == 8) printf("segment %" PRIu64 " %" PRIu64 "\n",lo,hi);
    } else stop("unrecognized mode");
    free(pr);
    return 0;
}
