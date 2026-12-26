# Spacing of reduced fractions

**Supplement to equation (3.3) · Kai Huang, Nankai University**

We derive the spacing estimate of [Han and Zhong, Lemma 3.3](https://arxiv.org/pdf/2611.38923v1#page=6). We follow their argument in Section 3, using two estimates of [Koukoulopoulos, Maynard and Yang](https://doi.org/10.1215/00127094-2024-0055) (KMY). The links below use the numbering of [arXiv:2404.14628v2](https://arxiv.org/abs/2404.14628v2).

Let $\mathcal D$ be a nonempty finite set of integers at least $2$. Let $F$ consist of all reduced fractions modulo one with denominator in $\mathcal D$. Write $d(x,y)$ for distance on the circle and set

```math
J=|F|=\sum_{a\in\mathcal D}\varphi(a),\qquad
0<\delta<\tfrac14,\qquad R=\delta/J.
```

Let $P$ count **ordered pairs** $(x,y)\in F^2$ with $0<d(x,y)\le R$. We prove

```math
P\ll \sqrt{\delta}\,J.
```

All implied constants are absolute. For fixed denominators we count the possible nonzero differences. The resulting bound contains a factor depending on the prime divisors of the denominators. We then use KMY to control the pairs for which this factor is large.

## Counting pairs with fixed denominators

Fix $a,b\in\mathcal D$, allowing $a=b$. Write $g=\gcd(a,b)$, $a'=a/g$ and $b'=b/g$. Set

```math
m=\mathrm{lcm}(a,b),\quad n=a'b',\quad X=mR.
```

For $t\ge 1$ define

```math
L_t(a,b)=\sum_{\substack{p\mid n\\p>t}}\frac1p ,
```

where $p$ runs over primes. Let $V(a,b)$ count the pairs in $P$ with respective denominators $a,b$. Since each difference is a multiple of $1/m$ modulo one, $V(a,b)=0$ if $X<1$. For $X\ge 1$ we will prove

```math
V(a,b)\ll R\,\varphi(a)\varphi(b)\exp(L_X(a,b)). \qquad (1)
```

For an integer $h\ne 0$, let $c(h)$ count the pairs of units $u$ modulo $a$ and $v$ modulo $b$ satisfying

```math
b'u-a'v\equiv h\pmod m.
```

Since $u/a-v/b=(b'u-a'v)/m$ and $R<1/2$, each pair counted by $V(a,b)$ determines a unique signed integer $h$ with $1\le |h|\le X$. Negating both numerators gives $c(-h)=c(h)$, so

```math
V(a,b)=2\sum_{1\le h\le X}c(h).
```

**Local counts.** By the Chinese remainder theorem, $c(h)=\prod_{p\mid m}c_p(h)$. For $i=v_p(a)$ and $j=v_p(b)$, the factor $c_p(h)$ counts solutions to the congruence modulo $p^{\max(i,j)}$ with $u,v$ units modulo $p^i,p^j$, respectively.

- If $i>j$, then $p\mid a'$ and $p\nmid b'$. Each unit $v$ modulo $p^j$ determines one $u$ modulo $p^i$, which is a unit exactly when $p\nmid h$. Thus $c_p(h)=\varphi(p^j)$ if $p\nmid h$ and is zero otherwise. This includes $j=0$, with $\varphi(1)=1$. The case $i<j$ follows by symmetry.
- If $i=j\ge 1$, both coefficients are units. Of the $p$ residue classes of $v$ modulo $p$, we must exclude $0$ and $-h/a'$. They coincide exactly when $p\mid h$. Each remaining class has $p^{i-1}$ lifts, and each lift determines $u$. Hence $c_p(h)$ is $p^{i-1}(p-1)$ if $p\mid h$ and $p^{i-1}(p-2)$ otherwise.

The primes with $i\ne j$ are exactly those dividing $n$. Divide each local count by $\varphi(p^i)\varphi(p^j)/p^{\max(i,j)}$. For $i\ne j$ the ratio is zero or $p/(p-1)$. For $i=j$ it is $p/(p-1)$ if $p\mid h$ and $1-1/(p-1)^2$ otherwise. Multiplication gives, for $h\ge 1$,

```math
c(h)\le \frac{\varphi(a)\varphi(b)}m
\frac{n}{\varphi(n)} f(h),\qquad
f(h)=\mathbf 1_{\gcd(h,n)=1}\frac{h}{\varphi(h)}.
\qquad (2)
```

**Averaging over differences.** The function $f$ is multiplicative. For each prime power $p^k$ with $k\ge 1$ we have $0\le f(p^k)\le 2\le k+1$, so $f$ is bounded by the ordinary divisor function. By [KMY, Lemma 6.1](https://arxiv.org/pdf/2404.14628v2#page=9),

```math
\sum_{h\le X}f(h)\ll
X\exp\left(\sum_{p\le X}\frac{f(p)-1}{p}\right).
```

For $p\mid n$ the summand is $-1/p$. Otherwise it is $1/(p(p-1))$, whose sum over all primes converges. Since

```math
\log\frac n{\varphi(n)}
=\sum_{p\mid n}\frac1p+O(1)
```

by expanding $-\log(1-1/p)$, the contributions from primes $p\mid n$ with $p\le X$ cancel. Thus

```math
\frac n{\varphi(n)}\sum_{h\le X}f(h)
\ll X\exp(L_X(a,b)).
```

Substituting into (2) and using $X/m=R$ proves (1).

## Summing over the denominators

By [KMY, Proposition 7.2](https://arxiv.org/pdf/2404.14628v2#page=10), for $y,t\ge 1$ we have

```math
\sum_{\substack{a,b\in\mathcal D\\
\mathrm{lcm}(a,b)\le y\\ L_t(a,b)\ge 1}}
\varphi(a)\varphi(b)
\ll e^{-t}y^{1/2}J^{3/2}.
\qquad (3)
```

To see this, take $Q=\max\mathcal D$, $\psi(q)=q\mathbf 1_{\mathcal D}(q)$, $\varepsilon=1/2$ and $C=s=1$. The proposition allows any nonnegative $\psi$. Its weight $\psi(q)\varphi(q)/q$ equals $\varphi(q)$ on $\mathcal D$ and vanishes elsewhere, so $\Psi(Q)=2J$. On the support, [KMY, (5.1) and (5.2)](https://arxiv.org/pdf/2404.14628v2#page=7) give

```math
D(a,b)=\frac{\max(b\psi(a),a\psi(b))}{\gcd(a,b)}
=\mathrm{lcm}(a,b),
\qquad \frac{ab}{\gcd(a,b)^2}=n.
```

Thus their prime sum is precisely $L_t(a,b)$, giving (3).

We now sum $P=\sum_{a,b\in\mathcal D} V(a,b)$, recalling that $X=R\mathrm{lcm}(a,b)$ varies with the pair. By (1), the pairs with $X\ge 1$ and $L_X(a,b)<1$ contribute at most a constant times $RJ^2=\delta J$.

For each remaining pair with $X\ge 1$ and $L_X(a,b)\ge 1$, let $j$ be the largest positive integer with $L_j(a,b)\ge 1$. Such a $j$ exists since $L_{\lfloor X\rfloor}\ge L_X$ and $L_t$ eventually vanishes. Then $X<j+1$ and

```math
L_X(a,b)\le L_{j+1}(a,b)+\sum_{k=2}^{j+1}\frac1k
\le 1+\log(j+1).
```

For a fixed $j$, apply (1) and then (3) with $t=j$ and $y=(j+1)/R$. The total contribution of this class is

```math
\begin{aligned}
&\ll R(j+1)e^{-j}\left(\frac{j+1}{R}\right)^{1/2}J^{3/2}\\
&=e^{-j}(j+1)^{3/2}\sqrt{\delta}\,J.
\end{aligned}
```

The series $\sum_{j\ge 1}e^{-j}(j+1)^{3/2}$ converges. Adding the first contribution gives $P\ll(\delta+\sqrt{\delta})J\ll\sqrt{\delta}\,J$, as claimed.

## Relation to the Lean proof

[`KLS.han_zhong_spacing`](SumFree/Spacing.lean) proves the same closed-radius estimate. The formal proof uses a different summation argument. [`row_pair_bound`](SumFree/PairCount.lean) controls a fixed pair of denominators. [`normalized_pair_sum` and `pfac_change`](SumFree/Spacing.lean) bound a weighted sum at radius $1/J$ and compare the Euler products at the two scales.
