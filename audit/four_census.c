/* A separate count of large-coefficient placements.
   No quadratic characters, neighbor sieves or progression tests occur here.
   This code counts and sums the inputs to those tests. The count and first
   moment are enough to catch many errors in the bounds, wheels and segments.
   All moment arithmetic is in Z/(2^64). */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t U;
typedef unsigned __int128 Big;
typedef struct { U count, sum; } Moment;
typedef struct { Moment part[3]; } Sums;
typedef struct { U step, cube; int sign; } Entry;

static U d, g, v, bits, cutoff, gap, avoid;
static int outer;
static Big X;
static signed char *mu;
static Entry *inc;
static size_t length;

static void error(const char *msg) {
    fprintf(stderr,"Invalid census input or invariant (%s)\n",msg);
    exit(1);
}
static U gcd(U a, U b) {
    return b ? gcd(b,a%b) : a;
}
static U sqroot(Big x) {
    U a = (U)sqrt((double)x);
    while ((Big)a*a > x) --a;
    while ((Big)(a+1)*(a+1) <= x) ++a;
    return a;
}
static Big cube(U u) { return (Big)u*u*u; }
static U croot(Big n) {
    U a = (U)cbrt((double)n);
    while (cube(a) > n) --a;
    while (cube(a+1) <= n) ++a;
    return a;
}
static U tri(U n) { return (U)((Big)n*(n+1)/2); }
static U squares(U n) { return (U)((Big)n*(n+1)*(2*n+1)/6); }

/* Among the positive integers <= n, count class j modulo 3 and
   sum their cubes. They have the form 3*i - h, starting at i=1. */
static Moment series(U n, U j) {
    U h = (3-j)%3, k = (n+h)/3;
    U t = tri(k);
    return (Moment){k,27*t*t-27*h*squares(k)+9*h*h*t-k*h*h*h};
}

static int by_step(const void *left, const void *right) {
    U a=((const Entry *)left)->step, b=((const Entry *)right)->step;
    return (a>b)-(a<b);
}

static void prepare(U max_c, U small) {
    U n = sqroot(max_c);
    if (n < avoid) n = avoid;
    if (n < small) n = small;
    mu = malloc(n+1);
    unsigned char *composite = calloc(n+1,1);
    if (!mu || !composite) error("sieve");
    for (U i=1; i<=n; i++) mu[i]=1;
    for (U p=2; p<=n; p++) if (!composite[p]) {
        for (U j=p; j<=n; j+=p) { composite[j]=1; mu[j]=-mu[j]; }
        for (U j=p*p; j<=n; j+=p*p) mu[j]=0;
    }
    free(composite);
    U divisors=0;
    for (U a=1; a<=avoid; a++) if (avoid%a==0 && mu[a]) ++divisors;
    inc = calloc((sqroot(max_c)+1)*divisors,sizeof *inc);
    if (!inc) error("inclusion-exclusion storage");
    for (U t=1; t*t<=max_c; t++) if (mu[t] && gcd(t,avoid)==1) {
        for (U a=1; a<=avoid; a++) if (avoid%a==0 && mu[a]) {
            U l=t*t*a;
            if (l<=max_c) inc[length++]=(Entry){l,l*l*l,mu[t]*mu[a]};
        }
    }
    qsort(inc,length,sizeof *inc,by_step);
}

/* Sum over squarefree c <= top, coprime to avoid. Use
   sum_{t^2 | c} mu(t) and sum_{a | (c,avoid)} mu(a).
   The first sum can be restricted to t prime to avoid because the
   second sum vanishes whenever c has a divisor in common with avoid. */
static Sums prefix(U top) {
    Sums ans = {0};
    for (size_t i=0; i<length; ++i) {
        U l=inc[i].step;
        if (l>top) break;
        U n=top/l;
        for (U j=0; j<3; ++j) {
            Moment m=series(n,j);
            Moment *out=&ans.part[l*j%3];
            out->count+=inc[i].sign*m.count;
            out->sum+=inc[i].sign*inc[i].cube*m.sum;
        }
    }
    return ans;
}

/* Class membership uses only c mod 3 since c^3 = 0,1,-1 mod 9.
   A mask of three counts the overlap of the two placements. */
static unsigned mask(U f, U j, U r) {
    if (d%3==0) return 3;
    U y=f*j*j*j*(r%9)*(r%9)%9;
    unsigned res=0;
    if (outer) {
        if ((y+v)%9==0 || (y+2*v)%9==0) res+=1;
        if (y==v%9 || y==2*v%9) res+=2;
    } else {
        if (y==0 || (y+v)%9==0) res+=1;
        if (y==0 || y==v%9) res+=2;
    }
    return res;
}

/* Count f*c^3*r^2 <= top. Below the split, decrease c and grow an
   accumulated table of allowed r. Above the split, fix r instead and
   use inclusion-exclusion for the c sums. In either direction the
   total is a sum of products of independent moments. */
static Moment count_region(U f, U start, U split, Big top, unsigned required) {
    Moment answer={0};
    U hi=croot(top/f);
    if (hi<start) return answer;
    if (split>hi) split=hi;
    if (split<start) split=start-1;
    if (split<hi) {
        Sums excluded=prefix(split);
        U limit=sqroot(top/(f*cube(split+1)));
        for (U r=1; r<=limit; ++r) {
            if (gcd(r,gap)!=1) continue;
            U y=croot(top/((Big)f*r*r));
            Sums all=prefix(y);
            for (U j=0; j<3; ++j) if ((mask(f,j,r)&required)==required) {
                answer.count+=all.part[j].count-excluded.part[j].count;
                answer.sum+=f*r*r*(all.part[j].sum-excluded.part[j].sum);
            }
        }
    }
    U r=0;
    Sums roots={0};
    for (U c=split; c>=start; --c) {
        if (!mu[c] || gcd(c,avoid)!=1) continue;
        Big m=f*cube(c);
        U last=sqroot(top/m);
        for (; r<last;) {
            ++r;
            if (gcd(r,gap)!=1) continue;
            for (U j=0; j<3; ++j) if ((mask(f,j,r)&required)==required) {
                roots.part[j].count++;
                roots.part[j].sum+=r*r;
            }
        }
        answer.count+=roots.part[c%3].count;
        answer.sum+=(U)m*roots.part[c%3].sum;
    }
    return answer;
}

int main(int argc, char **argv) {
    if (argc!=6 && argc!=7) error("expected d g h cut outer [split]");
    d=strtoull(argv[1],0,10); g=strtoull(argv[2],0,10);
    bits=strtoull(argv[3],0,10); cutoff=strtoull(argv[4],0,10);
    outer=atoi(argv[5]);
    U split=(argc==7 ? strtoull(argv[6],0,10) : 8388608);
    if (!d || d>36 || !g || d%g || bits<8 || bits>98 || cutoff<32 || cutoff>1048576
        || (outer!=0 && outer!=1) || split>33554432) error("parameters");
    v=d/g;
    X=(Big)1<<bits;
    gap=(outer && g%3!=0)?3*v:v;
    avoid=g*gap;
    Big upper=X+(outer?2*v:v)-1;
    U max_c=croot(upper);
    if (split>max_c) split=max_c;
    prepare(max_c,split);
    U streams=0,left=0,right=0,common=0,checksum=0;
    for (U f=1; f<=g; f++) {
        if (g%f!=0 || !mu[f] || gcd(f,gap)!=1) continue;
        U start=cutoff/f+1;
        if (f*cube(start)<=3*v) error("small endpoint");
        U hi=croot(upper/f);
        if (hi<start) continue;
        Sums a=prefix(hi), b=prefix(start-1);
        for (U k=0; k<3; k++) streams+=a.part[k].count-b.part[k].count;
        Big L=outer ? X-v-1 : X-1;
        Moment x=count_region(f,start,split,L,1);
        Moment y=count_region(f,start,split,L+gap,2);
        left+=x.count;
        right+=y.count;
        if (!outer) {
            common+=count_region(f,start,split,L,3).count;
            checksum+=x.sum+2*y.sum;
        } else {
            checksum+=x.sum+y.sum-gap*y.count;
        }
    }
    printf("census %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %d"
           " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           d,g,bits,cutoff,outer,streams,left+right-common,left,right,checksum);
    free(mu); free(inc);
    return 0;
}
