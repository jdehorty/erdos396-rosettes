---
title: "What the two endpoint labels cancel"
subtitle: "A signed determinant estimate at offset one and depth two"
date: "29 December 2026 • Private Number Rosette research"
geometry: margin=0.9in
fontsize: 11pt
---

## Result

The original binary estimate remains open. There is a joint statistic that cancels on the actual rows, including after restricting to long displacements. It measures the logarithmic mass of the primes at both endpoints. Its two factors share exactly the same input. The Lean file proves the centered small-prime calculation, its limiting cancellation and a subtraction identity for the actual signed sum. The passage to large prime labels, the thin-region bound and the impossibility example below are written arguments.

Fix an integer stride $A>0$, a bound $B\ge0$, and a finite set $P$ of primes above $B$ in one residue class modulo $A$. Set $M=\sum_{q\in P}1/q$. For $q>r$ in $P$, $N\le BX$, use
$$
 m=qt+1,\quad n=rt+1,\quad d=q-r,\quad
 1\le t\le\lfloor N/q\rfloor,\quad
 j(t)=d/\gcd(m,n)>J.
$$
Write $I_{qr}$ for this set of starts. Each occurrence is counted, including repeated images from different multiplier pairs. Throughout, $F_X$ tests smoothness at $\sqrt X$, $\rho_X=X^{-1}\sum_{a=1}^X F_X(a)$, $\beta_X=1-\rho_X$, and $Y_X=1-F_X$. Then
$$
 C_{>J}=2\sum_{q>r}\sum_{t\in I_{qr}}
     (Y_X(m)-\beta_X)(Y_X(n)-\beta_X).
$$
This equals the original centered smoothness sum since both signs reverse. It is twice Det.signedTail. The factor two restores the ordered-pair convention. There is no extra factor $1/(qr)$.

## 1. A joint cancellation proved in Lean

On each pair remove the finitely many prime circles dividing $qrd$ from those of size at most $\sqrt X$. Call the remaining set $S_{qr}$. Define
$$
 R_X(m)=\sum_{p\in S_{qr}}\log p\,(1_{p\mid m}-1/p).
$$
The dependence on $q,r$ is implicit. For the same prime $p$ on both sides, simultaneous hits would force $p\mid qn-rm=d$, impossible. For distinct primes $p,s$ the joint constraint has one start per $ps$ turns on every fixed class $t=a+di$, by the Chinese remainder theorem. Both single-factor counts are within one of their expected values. Expanding the centered product bounds the absolute sum over $0\le i<K$ by $3+1_{p=s}K/p^2$.

Summation with both logarithmic weights gives the checked estimate
$$
 \left|\sum_{0\le i<K} R_X(q(a+di)+1)R_X(r(a+di)+1)\right|
 \le 3(\log4)^2 X+4K(1+\log X).
$$
The first term uses Chebyshev's elementary bound on the sum of prime logarithms. For the diagonal use $(\log p)^2\le4p$. Since $j(t)$ depends only on $t\bmod d$, the restriction selects whole residue classes, each clipped at the exact endpoint. Divide by $(\log X)^2$ and sum over the fixed finite pool. The result is
$$
 \sum_{q>r}\sum_{t\in I_{qr}} R_X(m)R_X(n)/(\log X)^2=o_P(X),
$$
uniformly over $N\le BX$ and $J$. Joint.strip_joint consequently allows subtracting any multiple of this product with coefficient of magnitude at most four from the signed determinant sum, up to $o_P(X)$. This uses the earlier Mathlib-only LongWheel base and the prior determinant lag count. The statements are at Joint.pair_bound, Joint.one_tail, Joint.cancel and Joint.strip_joint.

## 2. Transfer to the actual forbidden labels on paper

Use the full distinct-prime mass
$$
 U_X(m)=\frac{1}{\log X}\sum_{\substack{p\mid m\\p>\sqrt X}}\log p.
$$
For $m\le X+1$ there is at most one distinct such prime. For larger permitted endpoints, keep the sum as written. The positive support is exactly the failure flag $Y_X$. All estimates below are for fixed $B,P$.

On any retained row, in summed absolute error $O_{B,P}(X/\log X)$,
$$
 U_X(m)-1/2 = -R_X(m)/\log X + \text{error}.
$$
Indeed $m$ runs injectively through positive integers at most $BX+1$. Replacing $\log m$ by $\log X$ costs $O_B(X)$ before division, by summing $|\log(m/X)|$. Powers beyond the first cost at most
$$
 (BX+1)\sum_{p}\log p/(p(p-1))=O_B(X).
$$
Removing the fixed primes dividing $qrd$ costs $O_P(X)$. Finally $\sum_{p\le y}\log p/p=\log y+O(1)$ follows by taking the logarithm of $\lfloor y\rfloor!$, bounding first-power rounding by Chebyshev and using the same convergent prime-power sum. Take $y=\sqrt X$. Both normalized quantities are bounded, so the summed estimate passes through products.

On each residue class the mean of $R_X$ has total error $O(\sqrt X)$ by ordinary progression counting. The centered binary bit also has sum $o(X)$ on these classes by the earlier single-site law with fixed slope and intercept. The first and last terms cost $O(1)$, and there are at most $d$ classes per pair. Thus
$$
 \sum_{t\in I_{qr}} U_X(m)U_X(n)=|I_{qr}|/4+o(X).
$$
Both centered logarithmic factors cancel jointly. This is a weighted assertion. The empirical binary center has not been changed.

## 3. The exact residual sign

For $u=U_X(m)$, $v=U_X(n)$, $b=\beta_X$, $Y=Y_X(m)$, $Z=Y_X(n)$, the finite identity is
$$
 (Y-b)(Z-b) = YZ-4b^2uv
     +4b^2(u-1/2)(v-1/2)+b[2b(u+v)-Y-Z].
$$
The last two terms sum to $o_P(X)$ by the preceding argument. Therefore
$$
 C_{>J}=2\sum_{q>r}\ \sum_{\substack{t\in I_{qr}\\Y=Z=1}}
            (1-4\beta_X^2uv)+o_P(X).
$$
The positive side now consists of joint failures with $uv<1/(4\beta_X^2)$. The negative side consists of those above that threshold. Equality contributes zero. The task is to bound the **signed balance**, not the number of pairs near the dividing curve.

The remaining sufficient condition along the earlier heaviest-residue pools is a nonpositive iterated upper limit for this last doubled sum divided by $M^2X$. First take $X$ to infinity with the pool fixed, then increase the pool bound $Y_{\rm pool}$, using for instance $J=\lfloor\sqrt{\log\log Y_{\rm pool}}\rfloor$. This deduction uses the earlier short-lag estimate on paper. The original PoolLaw allows other pools too.

## 4. A second, independent constraint on the endpoints

Here is a thin-region estimate using the finite residue sieve from the earlier Edges note. Work at fixed $q,r$. For labels $p,s>\sqrt X$ write $m=pa$, $n=sb$. Let $I,H\subset[1/2+\eta,1]$ be fixed intervals, $\eta>0$. Count rows with $\log p/\log X\in I$ and $\log s/\log X\in H$. The upper limit of this count divided by $X$ is at most $C_{B,q,r,\eta}|I||H|$.

To prove this, temporarily drop $t<\gamma X$ at cost $\le\gamma X$. Then $a$ lies between $q\gamma X^{1-\sup I}$ and $(B+1)X^{1-\inf I}$, and similarly for $b$. For fixed $a,b$, solvability gives $\gcd(a,b)=g\mid d$, with $q$ coprime to $a$ and $r$ to $b$. Permitted starts occupy one progression with step $ab/g$. On it the two putative primes are linear forms of slopes $qb/g$ and $ra/g$. Their cross-determinant has magnitude $d/g$. Every prime outside $2qrabd$ therefore forbids exactly two distinct residues.

Apply the earlier squarefree weight calculation with $Z_0=\lfloor X^{\eta/4}\rfloor$. There are no small-prime exceptions since $p,s>\sqrt X$. With $W(k)=\prod_{\ell\mid 2k}(1-1/\ell)^{-2}$ the bound per cofactor pair is
$$
 O_{B,q,r,\eta}\left(\frac{X\,W(a)W(b)}{ab\log^2 X}+1+Z_0^4\right).
$$
There are $O_B(X^{1-2\eta})$ cofactor pairs. The accumulated remainder is $o(X)$. Using $\sum_{k\le V}W(k)\ll V$ from Edges, dyadic subdivision gives $\sum W(a)/a\ll 1+|\log\gamma|+|I|\log X$ on the displayed interval, and similarly for $b$. Take $X$ to infinity and then $\gamma$ to zero. This proves the claim, without replacing actual weights by an independent model.

Every fixed continuous graph in the interior, including power relations between the labels, consequently carries negligible mass in shrinking neighborhoods. Cover it first by finitely many rectangles of arbitrarily small total area. The omitted strip just above $1/2$ costs $O_{B,q,r}(\eta X)+o(X)$ by summing multiples and using $\sum_{p\le y}\log p/p=\log y+O(1)$. Labels above $X$ cost $o_B(X)$ by prime counting. These arguments are for each fixed pool before the outer limit. This yields no uniform rate as the prime pool grows.

## 5. Two controls that test different claims

**Copied label.** Keep the positive-offset geometry but use $U_X(t)$ on both sides. The product becomes a square. This violates the genuine endpoint rule. The shared mass now need not cancel. It tests whether the proof uses the difference between the two actual inputs.

**Diffuse coupling.** Even correct separate limiting distributions, exclusion of thin curves and zero logarithmic covariance do not force the binary conclusion. Put mass $1-\log 2$ at zero and density $du/u$ on $(1/2,1]$ to form a probability measure $\mu$. This is the single-label limit at the fixed cutoff: reciprocal prime sums on power intervals follow from the logarithmically weighted estimate by partial summation, and first-power rounding is $o(X)$. Define
$$
 g(u)=\begin{cases}
 -\log(9/8)/(1-\log2), & u=0,\\
 1, & 1/2<u\le3/4,\\
 -1, & 3/4<u\le1.
 \end{cases}
$$
Then $|g|\le1$, $\int g\,d\mu=0$, $\int ug\,d\mu=0$. The coupling with density $1+\theta g(u)g(v)$ relative to $\mu\otimes\mu$ for $0<\theta<1$ has the right marginals and even constant conditional first moments. There is no positive-label diagonal mass. But its joint failure probability exceeds $(\log 2)^2$ by $\theta\log^2(9/8)$. This abstract model does not obey all integer constraints. It identifies the missing information without contradicting PoolLaw.

## Finite checks and scope

In 30 configurations the program verifies the exact row sum, the clipped energy decomposition, the signed pivot identity, the same-prime exclusion and the per-class residue bound. Integer scores are exact. Logarithmic identities use floating-point checks. At $X=N=1048576$, $J=1$, the ten-prime test gives normalized binary contribution $0.016213$, centered large-prime product $0.015879$, and copied control $0.571569$. The normalized pivot sum by itself is $0.195127$ there. Its finite corrections are substantial. It would be incorrect to treat it as a numerical approximation at this scale.

No outside joint distribution theorem or external proof project is used. The framework is Justin Dehorty's Number Rosettes. The earlier determinant change of variables was inspired by the arithmetic graph in the OpenAI joint Dickman work. The present result uses elementary prime circles, logarithmic factorization and the two-coordinate residue count. No claim of priority or public submission is made.
