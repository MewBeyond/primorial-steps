# Primorial steps in progressions of k-full integers

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成

[Paper](paper/primorial-steps.pdf) · [LaTeX](paper/primorial-steps.tex) · [Lean entry point](lean/Steps.lean) · [Theorem map](checks/claims.md) · [Kernel report](checks/lean.txt) · [Reproduce the checks](#reproduction)

Let $P(m)$ be the product of the primes at most $m$. A positive integer is $k$-full if each of its prime factors occurs at least $k$ times. Write $d_m(k)$ for the least positive step of a progression of $m$ positive $k$-full integers. At order two the question is suggested in [Section 7 of the original paper](https://personal.math.ubc.ca/~bennett/BaBeCh-IJNT-2023.pdf#page=24).

**Main result.** Assume one integer $abc$ inequality, (I) below. Then

$$
d_m(k)=P(m)^k \qquad\text{for all but finitely many pairs } m\ge 4,\quad k\ge 2.
$$

For example, with $m=5$ and $k=2$ the predicted step is $900$. The six terms $900,1800,2700,3600,4500,5400$ give two starts. The next term has a prime factor $7$ of exponent one. Theorem A explains exactly when this missing prime stops a run.

The equality for all lengths and orders together remains open. Restricting to progressions whose reduced last term is at most the square of the length, we prove the minimum unconditionally for every such pair. We also give a separate length-four result using a bound for triples and two finite checks.

[Theorems T–W](#detecting-zeros-from-minima) give unconditional equivalences with Dirichlet GRH. It suffices to test how far the minima fall below their predicted growth at infinitely many factorial moduli. Even the lengths $j^{100}$ suffice.

[Theorems Y–AB](#larger-heights-and-squarefree-terms) extend both step windows unconditionally to reduced height $m^{913/234-\varepsilon}$ for large lengths. The same method counts squarefree numbers in every residue class up to moduli $X^{679/913-\varepsilon}$. It also bounds the least number of errors possible in a short shift of the squarefree sequence.

## Results and hypotheses

Letters A–AB are the paper's main theorems. Parenthesized letters are inputs or tests. The [theorem map](checks/claims.md) links each statement to the Lean declarations and identifies the external inputs.

For a progression $N+id$ with $0\le i\lt m$ write $g=\gcd(N,d)$, $a=N/g$, $b=d/g$, $H_n=a+(n-1)b$, $H=H_m$. All starts and steps are positive integers. Write $q(d)$ for the first prime not dividing $d$, and $p_m$ for the first prime above $m$.

The radical counts each prime divisor once. The two alternative inputs for the long progressions are

$$
\begin{aligned}
\text{(S)}\quad (x+31y)^{29}&\le C\operatorname{rad}\Big(\prod_{j=0}^{31}(x+jy)\Big),\\
\text{(I)}\quad (u+v)^{511}&\le K\operatorname{rad}(uv(u+v))^{512}.
\end{aligned}
$$

The first ranges over coprime $x\ge y\gt 0$, the second over coprime $u,v\gt 0$. The constants are positive integers. Define $C_{11}=11^{511}K(10!)^{512}(11^{512}+1)$. In length test $j=1,2$ take $(s_j,t_j)=(59,17),(92,29)$ respectively. At $m\ge1025$ either of the following suffices.

- Assume (S) and $4^{s_j}C^2\le m^{19}$, or assume (S), $m\ge2^{192}$ and $4^{s_j}C^2\le m^{45}$.
- Assume (I), $m\ge2^{192}$ and $4^{t_j}C_{11}^2\le m^3$.

See [the external abc preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf) and §2 for the specialization. The Lean 4.24.0 library takes the inequalities as arguments.

### Two step windows and a four-term test

**A.** For $m\ge4$, $k\ge2$, $n\ge m$ and $1\le d\le W_m^k$ with $W_m=P(m)2^{\lfloor m/64\rfloor}$, the first $n$ terms are $k$-full and $H_n\le n^2$ if and only if

$$
d\text{ is }k\text{-full},\qquad N=ud,\qquad 1\le u\le q(d)-n.
$$

The height restriction can be dropped under the first length test in §1.

**B.** In either regime the least feasible step is $P(m)^k$. All its starts have $1\le u\le p_m-m$. In the window, the feasible steps are the $k$-full multiples of $P(m)^k$. Each has maximum run length $q(d)-1$, attained only from $N=d$.

**C.** Under the first length test, $tP(m)^k$ for $1\le t\lt p_m^k$ works exactly when all prime factors of $t$ are at most $m$. The start range is unchanged until $t=p_m^k$, when the next prime replaces $p_m$.

**D.** At $n=m$ the same classification needs no external input under any of five explicit height bounds. Here $\tau$ is the divisor count, $L\ge1$ is integral and $2\le r\le k$ is integral.

- $m\ge 2^{60}$ and $4\tau(b)H\le m^3$.
- $m\ge 2^{192L}$ and $H\le L^2m^3$.
- $m\ge 4^{4r}$ and $H\le m^r$.
- $m\ge 2^{6L+9}$ and $H\le (Lm)^k$.
- $H\lt 2^k$.

**E.** Require $d\nmid N$. For $m\ge 2^{33}$ use the explicit prime estimate (Q) modulo three. At $H\le m^2$ the minimum is

$$
2\big(P(2m)/2\big)^k.
$$

Through $2(P(2m)2^{\lfloor m/256\rfloor})^k$ all solutions have $b=2$, odd $a\le m$, $g$ itself $k$-full and $(P(a+2m-2)/2)^k\mid g$. These conditions suffice. At the minimum all such odd $a$ with $a+2m-2\lt p_{2m}$ work. The second and fourth height extensions in D apply here as well, with $6L+15$ in place of $6L+9$. The second length test removes the height bound.

**F.** Under (I) both windows hold without height restrictions when either the length or the order reaches its explicit threshold in §1, retaining the baseline hypotheses of each window. In particular the set of exceptional pairs for the first minimum is finite. Alternatively at $k\ge3$ it suffices that $J^3 B^{1024}\lt 2^{1012k}$ with $J=81^{511}K$ and $B=W_m$ or $P(2m)2^{\lfloor m/256\rfloor}$ respectively.

**G.** Under (I) we give equivalent finite tests for every length at order two and for all lengths and orders together. The quantity $T_k$ is the product of distinct primes occurring with valuation between $1$ and $k-1$ in at least one reduced term. On the finite boxes in §1 one checks $bT_k^k\ge P(m)^k$. We have not evaluated these general tests.

**H.** Under the triple estimate (P) in §1 for powerful triples, the classification at step at most $36$ is equivalent to two finite checks. Both integer searches give only

$$
36,\quad72,\quad108,\quad144.
$$

The proof uses [Theorem A of the triples preprint](https://hexagonmath.org/pdf/2612.06749v1). Lean verifies the equivalence, including the bounds and the continued-fraction reduction. [The two searches](checks/four.txt) evaluate the checks outside Lean. A separate [64-bit scan](checks/sweep64.txt) has the explicit cutoff $N+(m-1)d\le 2^{64}-1$.

### Allowed reduced steps and prime races

**I.** For any fixed nonempty set of positive reduced steps $b$, exactly one minimizes

$$
\lambda_b=\frac{1}{\varphi(b)}\sum_{1\le j\le b,\ \gcd(j,b)=1}\frac{b}{j}.
$$

In fact the rates are pairwise distinct. Let $\rho$ be the minimum. For all sufficiently large $m$, simultaneously in $k\ge 2$, this single $b$ describes every solution in $\log d\le k(\rho+\varepsilon)m$ for some $\varepsilon\gt 0$. At $H\le m^2$ the result is unconditional. The Lean proof includes the fixed-modulus prime number theorem. Removing the height cap uses either (S) or (I). The cost $C_m(a,b)$ in (39) is the product of primes $p$ with some integer $1\le j\le b$ coprime to $b$ satisfying $jp\le H$ and $jp\equiv a\pmod b$. In this window the precise remaining conditions are $a\lt m$, $g$ itself $k$-full and $C_m(a,b)^k\mid g$. The least step is the minimum of $bC_m(r,b)^k$ over the reduced representatives $1\le r\le b$. The winning residue is unique and independent of $k$ at each such length.

**J.** For $b\ge t\ge2$ the first prime at least $t$ wins when $t\lt 512$ or its gap from $t$ is at most $(\log t)^2$. The cited finite gap bound (50) covers $t\le 4\cdot10^{18}$. With (50) and the RH-based estimate (51), the only other possibility is the least prime square at least $t$. A rational comparison decides. We do not claim that a square ever wins.

**K.** Under the prime sum conditions `Signals` of the paper, every reduced residue at a fixed modulus gives the smallest and largest representative cost on respective sets of lengths of positive lower density. The comparisons allow any fixed multiple of $k\sqrt m$ as a margin in logarithms. For finitely many moduli the theorem isolates either sign of a single centered coordinate for both the radical product and the least common multiple. Lean proves this from (61)–(62) and the specified one-sided behavior. The paper derives these conditions from GRH for the relevant primitive Dirichlet functions, including the zeta function.

**L.** For $b=3,4,6$ the classical prime-counting oscillation (68) in both orders implies that each ordering with those margins occurs at arbitrarily large lengths. This input is unconditional.

### Fixed length and order

Hold $m,k\ge2$ fixed, put $X=N+(m-1)d$, and take the lower limit of $\log Y/\log X$ over valid progressions as $X$ tends to infinity. Denote this index by $\theta_Y$. The progressions for different statistics can differ.

**M.** Use the family (F) of integer $abc$ inequalities at exponents $e/(e-1)$ for every integer $e\ge2$. Set $u=k((k-1)m-k)$, $s=\max(0,u+k-k^2)$ and $c=\max(0,u-k^2)$. The bounds are

$$
\theta_d\ge\frac{u}{\max(u+k-1,k^2)},\qquad
\theta_N\ge\frac{s}{s+k-1},\qquad
\theta_g\ge\frac{c}{c+k-1}.
$$

**N.** Write $P_k(x)$ for the largest perfect $k$-th power dividing $x$. At orders three, five and every even order at least four, $P_k(x)P_k(x+1)$ divided by $x^{k/(k-1)}$ is at least a positive constant times the respective factor below along unbounded sequences, unconditionally.

$$
\begin{cases}
(\log x/\log\log x)^{3/2} & k=3,\\
\log x & k=5,\\
(\log x)^{1-\log 2/((k-1)\log k)} & k\ge4\text{ even}.
\end{cases}
$$

Both notions of full part for a fixed block inherit this lower bound. Their upper bounds with any positive power loss use (F).

**O.** The first two lower exponents in M have matching unconditional constructions when $m=2$, $k=3,5$ or $k$ is even. The constants can tend to zero at $m\ge3$ for the orders in N and at $m\ge4$ for order two.

**P.** The gcd exponent has a matching unconditional upper construction for $m=2$, for $k=2,3$, and whenever $3\mid k$, $4\mid k$, $k\equiv3\pmod4$ or $k\equiv6\pmod8$. For $m\ge3$ and $k\ge3$ in the four divisibility or residue cases, put $D_0=k^2,k^2,(3k-1)/2,3k-2$ respectively. For each fixed $j\ge0$ take $e=D_0^j$ and $A=(ce+2k^2)/(k-1)$. The construction gives $g^{A+e}\ll X^A$ along an unbounded sequence. The exponents approach the endpoint. The direct constructions for $m=2$ or $k=2,3$ give bounded constants there.

### A polynomial construction without a radical hypothesis

**Q.** Let $F$ be a separable integer polynomial of degree $d\ge2$. For each $k\ge2$, any prescribed residue class and each fixed depth $h\ge0$, there are arbitrarily large positive $x$ in the class with

$$
D^k\mid F(x)\ne0,\qquad D^k\ge x^{\alpha_h(d)}\exp\Big(\frac{\eta\log x}{\log\log x}\Big)
$$

for some $\eta\gt 0$. Here $\alpha_0(d)=1$ and $\alpha_{h+1}(d)=1+\alpha_h(kd(d-1))/(kd)$.

**R.** For $k=r\ell\ge 3$ with $r\ge2$, (111)–(112) apply Q to a small factor of a two-level polynomial. For odd orders we start from [Theorem F of the earlier construction](https://github.com/IulianRobert94/erdos367-rfull-consecutive/tree/6cfe6aa39dddbcd1bbe9e44a818a4f6c424bc8a7). We obtain the extra exponential factor and then a strict gain in the power. With $J,e,d$ from (111) put $\beta=(ke+\alpha_h(d))/J$. In addition to the bound for $P_k(x)P_k(x+1)$ with exponent $\beta$, this bounds both block statistics from below. With $\sigma(L)=k(L-\beta)/(1+k(L-\beta))$ there are separate upper constructions at $m\ge3$ for the step and start with exponents $\sigma(m),\sigma(m-1)$ and a saving by the exponential factor of Q with a possibly different constant.

**S.** Take $L=kd-1$. In (129) replace $(J,e,d)$ in the formula for $\beta$ by $(JL,eL+d,d(L-k))$. All conclusions of R hold at every fixed depth in the two cases below. The shorter first substitutions have the following exponents at depth zero. Both beat every fixed depth in R with the same $(k,r)$.

| Order | Reduced parameter $r$ | Exponent | Gap to $k/(k-1)$ |
|---|---|---|---|
| 7 | 7 | $88103/75551$ | $239/453306$ |
| 9 | 3 | $229231/203775$ | $127/1630200$ |

The expected neighbor endpoint at odd orders starting at seven remains open here.

### Detecting zeros from minima

**T.** For each pair $b,m\ge1$ choose any integer $\kappa(b,m)\ge2$. Let $D_b(m)$ be the least step for this order and length under the restrictions $d/\gcd(N,d)=b$ and $H\le m^2$. Use zero for an empty set with $\log 0=0$, affecting only finitely many lengths at each fixed modulus. Define

$$
R_b(m)=\frac{\log D_b(m)-\log b}{\kappa(b,m)}-\lambda_b m.
$$

A modulus passes when the following holds for every real $\sigma\gt 1/2$.

$$
\sum_{m\ge1}\frac{\max(0,-R_b(m))}{m^{1+\sigma}}\lt\infty.
$$

The following statements are equivalent.

1. Dirichlet GRH for all primitive characters, including level one.
2. Every positive integer $q$ divides some $a\ge2$ for which $a^e$ passes at arbitrarily large positive exponents $e$.
3. Every $b\ge1$ passes even with $|R_b(m)|$ in the numerator and any other choice of orders.

For one fixed $a\ge2$, the test at arbitrarily large powers of $a$ is equivalent to nonvanishing on $1/2\lt\Re s\lt 1$ for every character modulo every positive power of $a$. It gives the absolute-value bound throughout that tower for all choices of orders.

Both directions, including the prime estimates needed for the forward implication, are formalized in Lean. The [primitive-character statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean#L71-L84) specifies the excluded integers. The equivalence itself uses no external GRH proof. It does not establish the truth of GRH independently.

**U.** Each of the following is also equivalent to Dirichlet GRH, for any choice of the orders.

- Infinitely many factorials $n!$ pass.
- Every positive integer divides some passing powerful number.
- For every positive integer $q$ and every $B\ge1$, some passing multiple $b$ of $q$ has $M(b)\ge B$, where $M(b)=\varphi(b)^2/(b\operatorname{rad} b)$.

The factorials can be replaced by any sequence $b_n\ge1$ with $M(b_n)\to\infty$ in which every positive integer divides all sufficiently late terms.

**V.** For such a sequence take $\Omega$ to be the supremum of $1/2$ and the real parts of all zeros of Dirichlet $L$-functions in $1/2\lt\Re s\lt1$. Alternatively take $b_n=a^{n+1}$ with fixed $a\ge2$, using only characters modulo the positive powers of $a$ in that supremum.

At $b=b_n$ take $E(m)=R_b(m)$, its negative part, or any sequence with absolute value eventually between $\max(0,-R_b(m))$ and $|R_b(m)|$. Let $T_n$ consist of the $t\ge1/2$ meeting the chosen test. One test is $|E(m)|\le m^t$ for every sufficiently large $m$. The other test, for any real powers $p_m\ge1$, is

$$
\sum_{m\ge1}\left(\frac{|E(m)|}{m^t}\right)^{p_m}\frac1m\lt\infty.
$$

Then $\inf T_n\to\Omega$ uniformly over these choices, including the orders. Given $\sigma_n\gt u$ tending to $u$, membership $\sigma_n\in T_n$ infinitely often and membership eventually are each equivalent to $\Omega\le u$. In particular **one series per factorial suffices**. For any positive $\varepsilon_n\to0$, Dirichlet GRH is equivalent to convergence for infinitely many $n$ of

$$
\sum_{m\ge1}\frac{\max(0,-R_{n!}(m))}{m^{3/2+\varepsilon_n}}.
$$

**W.** Fix $0\lt\gamma\le1$. All the claims on $T_n$ in V hold if the bounds on $|E(m)|$ use the errors at $s_n(m)$ with $|s_n(m)-m|=O_n(m^{1-\gamma})$. Keep the original weights. The maps may repeat lengths, and their implied constants may depend on $n$.

For an especially sparse test fix any positive integer $r$. Select one length $a_{n,j}$ from each interval $[j^r,(j+1)^r)$. At that length take a single error $E_j$ as above. Use $t\ge1/2$ and test either $|E_j|\le j^{rt}$ eventually or convergence of

$$
\sum_{j\ge1}\left(\frac{|E_j|}{j^{rt}}\right)^{p_j}\frac1j.
$$

The conclusions of V hold uniformly over all the selections. In particular Dirichlet GRH is equivalent, for any positive $\varepsilon_n\to0$, to convergence for infinitely many $n$ of

$$
\sum_{j\ge1}\frac{\max(0,-R_{n!}(a_{n,j}))}{j^{1+r(1/2+\varepsilon_n)}}.
$$

One can take $a_{n,j}=j^{100}$ and use order two throughout. This is a criterion with an infinite series at each tested modulus.

### A lead throughout a whole interval

**X.** Assume the signals in K and the absence of zeros with $1/2\lt\Re s\lt 1$ at the given moduli. Both follow under the Dirichlet GRH hypothesis of K. Fix $C\ge0$ and $0\lt\gamma\le1$. For either choice of sign and any entry there is $B\ge0$ such that for every $A\ge0$ the following holds for a set of centers $m$ of positive lower density.

At **every** length $n$ with $|n-m|\le Cm^{1-\gamma}$, both centered logarithms at the chosen entry, multiplied by the negative of the sign, exceed $A\sqrt n$. All other entries are bounded by $B\sqrt n$ in absolute value for both logarithms. At a single modulus the chosen entry is also least for sign $+1$ or greatest for sign $-1$, with logarithmic step margin greater than $kA\sqrt n$ for every $k\ge2$.

For any fixed integer $r\ge1$ the conclusions also hold on entire blocks $[j^r,(j+1)^r)$ for a set of **indices** $j$ of positive lower density. The constant $B$ can depend on $r$. Both density statements give at least $cY$ successes in every sufficiently large $[Y,DY]$ for some $c\gt0$ and integer $D\ge1$, which may depend on $A$.

### Larger heights and squarefree terms

**Y.** Fix $\gamma\lt913/234$. On every primitive progression $v_i=a+ib$ of length $m$ with $H\le m^\gamma$, let $L_m$ be the least common multiple of the terms. Include a prime once in $T_k$ if its exponent in some $v_i$ lies strictly between zero and $k$. Uniformly for $k\ge2$, there is a $\delta\gt0$ depending only on $\gamma$ such that

$$
0\le\log L_m-\log T_k\ll_\gamma m^{1-\delta}.
$$

For $2\le\gamma\lt913/234$ and sufficiently large $m$, A and B hold with $H_n\le n^\gamma$ and E holds with $H\le m^\gamma$ in its second window. This includes the classifications, the minima and the starts. These conclusions are unconditional, uniformly for $k\ge2$. The eventual prime estimate used here is proved in Lean. The explicit threshold in E uses the stated prime input.

**Z.** Write $S_m(a,b)$ for the number of squarefree terms $a+ib$ with $0\le i\lt m$. Define

$$
D(q)=\frac{6}{\pi^2}\prod_{p\mid q}(1-p^{-2})^{-1},
\qquad
D_g(b)=D(gb)\prod_{p\mid g,\ p\nmid b}(1-p^{-1}).
$$

For primitive $a,b$ with $H\le m^\gamma$, $\gamma\lt913/234$, and squarefree $g\le m^A$ for any fixed integer $A\ge0$, there is a $\delta\gt0$ such that

$$
\tau(g)\left|S_m(ga,gb)-mD_g(b)\right|\ll_{\gamma,A} m^{1-\delta}.
$$

Here $\tau(g)$ counts positive divisors. The count is at least $\rho m/\tau(g)$ for each fixed $\rho\lt 6/\pi^2$ and all sufficiently large lengths. One can instead assume $(gH)^\beta\le m$ for fixed $\beta\gt234/913$ without separately restricting $g$. A nonsquarefree common factor forces zero.

### All moduli and approximate returns

**AA.** Let $A(X;q,r)$ count the positive squarefree integers at most $X$ in class $r$ modulo $q$. Put $g=\gcd(q,r)$ and $b=q/g$. We allow $r=0$. Let

$$
\theta=\frac{679}{913}\gt\theta_0=\frac{145003}{195004}\gt\frac{29}{39},\qquad \eta_0=\frac{1}{4\cdot195004}.
$$

For each fixed $\alpha\lt\theta$, there is an $\eta=\eta(\alpha)\gt0$ such that uniformly for $q\le X^\alpha$ and every class with $g$ squarefree,

$$
\tau(g)\left|A(X;q,r)-\frac Xq D_g(b)\right| \ll_\alpha \frac{X^{1-\eta}}q .
$$

For $\alpha\lt\theta_0$ we may take $\eta=\eta_0$. For reduced classes, one may also center the count at the mean over the reduced classes. For each fixed $\kappa\gt1/\theta$ and all sufficiently large $q$, the class of $r$ has a positive squarefree representative below $q^\kappa$ exactly when $g$ is squarefree. This includes $\kappa=39/29$.

The proof counts the indices whose terms have a large square divisor. On each window a determinant gives a polynomial through the points. A smaller determinant on smooth residue classes gives a bound for their number. Reversing the order within each block gives a size bound even when the starting point is large compared with the step. This works also when the window origin shares factors with the step. The largest family has 273,001,940,800 columns. Lean uses formulas for the sums of their exponents. The proof never constructs this matrix. For small steps the spread of points near the two ends of a line bounds the size of the required residue partition. These arguments are unconditional.

**AB.** Use positive integer parameters. Let $w(n)$ be the squarefree indicator. Count the indices $1\le n\le X$ with $w(n)=1$ and $w(t+sn)=0$ by $E_X(s,t)$. Write $\mathcal D_X(t)$ for the number of mismatches between $w(n)$ and $w(n+t)$ on the same prefix.

For fixed $0\lt c\lt\theta/2$, all sufficiently large $X$, $512\le Y\le X^c$ and $ts^2\le4^{6Y}$,

$$
E_X(s,t)\ge\min\left\lbrace \frac{X}{36864Y\log Y},\frac{X^2}{42467328(Y^4+X)}\right\rbrace.
$$

For all $X\ge1$ and $Y\ge512$, at least $4^{4Y}/2$ positive shifts $t\le4^{6Y}$ have $\mathcal D_X(t)\le52X/(Y\log Y)$. Consequently, for large $X$ and $Y\ge512$ with $Y^3\le X\log Y$,

$$
\min_{1\le ts^2\le4^{6Y}} E_X(s,t)
\asymp \min_{1\le t\le4^{6Y}}\mathcal D_X(t)
\asymp\frac X{Y\log Y}.
$$

One can also impose $s=1$ in the first minimum. For $\delta\lt\min(1-c,2-4c)$, at all large $X$ the inequality $E_X(s,t)\le X^\delta$ implies $ts^2\gt\exp(X^c)$. In particular every exact return exceeds $\exp(X^{29/78})$, even allowing up to $X^\delta$ lost ones for any fixed $\delta\lt20/39$.

The positive-exponent question on [squarefree returns](https://www.erdosproblems.com/675) was already answered. The paper compares [one-sided shifts](https://boonsuan.github.io/erdos675_squarefree.pdf) and [results with and without an abc premise](https://github.com/LetianCheng-Math/erdos-squarefree-lean).

## Reproduction

Use Lean 4.24.0 and the [locked dependencies](lean/lake-manifest.json). Mathlib is pinned at [the v4.24.0 commit](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). Start at the repository root. Set `LEAN_NUM_THREADS` to `2` for the whole terminal, including Lake. On PowerShell use `$env:LEAN_NUM_THREADS = '2'`.

```sh
export LEAN_NUM_THREADS=2
cd lean
lake exe cache get
lake env python -B ../audit/verify_lean.py
cd ..
```

The verifier compiles all local modules afresh, serially, at trust level zero with warnings fatal. It removes prebuilt copies of the project from its search path. [Kernel.lean](lean/Kernel.lean) then replays the declarations in a library-only environment and checks the collective foundations against `propext`, `Classical.choice` and `Quot.sound`. The report includes generated theorem declarations. The final section of the paper distinguishes the conditional statements, the externally evaluated predicates and the unconditional constructions.

### Arithmetic

Use Python 3.12 with the versions in [requirements.txt](audit/requirements.txt). Use a C11 compiler with unsigned and signed 128-bit integer support, such as GCC or Clang on a 64-bit target. Substitute `--cc zig cc` for `--cc cc` to use Zig as the driver.

```sh
python -m pip install -r audit/requirements.txt
python -B audit/run.py --cc cc
python -B audit/run.py --cc cc --deep --full
```

The first run regenerates the small certificates, checks the [arithmetic](checks/arithmetic.json), [extensions](checks/extended.json) and [selection](checks/selection.json), and tests the [three exponents](checks/three.json), [conic](checks/conic.json), [grid](checks/grid.json), [transfer](checks/transfer.json) and [short substitutions](checks/short.json). The [inverse tests](checks/inverse.json) compare integer minima and character sums and check analytic identities with ball arithmetic, including finite quadrature with tail bounds. The [changing-modulus checks](checks/moduli.json) test the radical and totient inequalities, orders of vanishing and truncations at changing levels. The [sampling tests](checks/sampling.json) include two computations of the Fourier kernel, a comparison of two energy expansions and 1,459 minima over 8,535,395 trial starts in total. The [interval tests](checks/intervals.json) factor the original terms, match both extreme classes pointwise at 3,999,604 modulus and length pairs, and count full blocks twice. The [box tests](checks/boxes.json) include a ten-column counterexample to full translation. The [curve tests](checks/curve.json) compute three 253-row determinants exactly. The [tangent tests](checks/translated.json) check both translations and all five size ranges. The [larger determinant tests](checks/frames.json) count every monomial, check the quadratic labels and certify the inequalities by rational vertex enumeration. The [reversed-block tests](checks/reflection.json) sum degrees, check the two changes on 2,900 expansions, compare five pairs of determinants and test the endpoint partition on 1,617 sloping lines. The [squarefree tests](checks/free.json) compare the truncated counts and local factors with a direct sieve. The [return tests](checks/returns.json) scan shifts, check prime intersections and count errors on rectangles in both orientations.

The command also runs the C programs against small dense sieves and independently recomputes 74 inclusion-exclusion records. It uses the saved search outputs for the larger ranges.

The second run repeats the full searches and the two exact [order-five divisions](checks/quintic.json). The large cases require substantial CPU and memory. The two length-four enumerations use different pairs of terms and different procedures for solving the coefficient equations. Sections 14–16 describe their common input, integer ranges and checks.

For separate runs with precompiled executables in a directory named `bin`, use `python -B audit/run.py --programs bin`. Individual scripts accept `--help`. All verification commands leave the saved records intact.

### Paper and consistency

```sh
python -B audit/paper.py
python -B audit/paper.py --build --pdf rebuilt.pdf
python -B audit/claims.py
```

The build command uses Tectonic with its TeX resources. It rejects TeX diagnostics and supplies an explicit Unicode map for the six Chinese glyphs in the credit when the PDF backend omits it. The check verifies A4 dimensions, embedded fonts and extractable credit text. The theorem map records the scope of each result. The consistency script checks the reviewed statements, links and source fingerprints for drift. It complements the mathematical comparison and kernel replay.
