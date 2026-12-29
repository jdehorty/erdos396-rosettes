---
title: "Which prime pairs survive the shift by one?"
subtitle: "Number Rosettes • A Lean-checked reduction of the fixed PoolLaw test"
date: "29 December 2026 • Private research notes"
geometry: margin=0.92in
fontsize: 11pt
colorlinks: true
---

## Two numbers that encode a pair

At $X=100$ a prime above 10 can veto an integer. Use multipliers $q=5$ and $r=3$ at the **same** start $t=15$. The two readings are
$$
5\cdot15+1=76=19\cdot4,\qquad
3\cdot15+1=46=23\cdot2.
$$
The forbidden labels are $p=19$ and $s=23$. Keep just the second cofactor $b=2$ and the signed difference $e=s-p=4$. These recover the two labels under a size condition. Indeed
$$
p\mid qbe+r-q=5\cdot2\cdot4+3-5=38.
$$
Only one prime above 10 can divide 38. It is 19. Adding 4 recovers 23. The two congruences recover the unique start in the allowed interval.

This observation removes a growing region of prime pairs from the estimate. **The remaining upper bound is open.** No fixed positive offset has been deduced from an average over offsets.

## What the fixed problem requires

At depth $L=2$ let $F_X(m)$ test whether a positive integer has no prime factor greater than $\sqrt X$, and let $\rho_X$ be its empirical mean through $X$. For a finite pool $P$ of distinct primes define
$$
 M=\sum_{q\in P}1/q,\qquad
 E(X,N)=\sum_{1\le t\le N}\left(\sum_{q\in P,\ qt\le N}
             (F_X(qt+1)-\rho_X)\right)^2 .
$$
The inner sum has unit coefficients. Every occurrence is counted. There is no smoothness restriction on $t$.

Fix a stride $A>0$, a lower bound $B$ and a moving endpoint $N(X)\le BX$ eventually. For every $R$ and every $\delta>0$, the goal is to choose a **fixed finite pool** above $B$, all in one residue class modulo $A$, with $M>R$, so that $E(X,N(X))\le\delta M^2 X$ eventually. The unrestricted statement requires every finite positive offset set and every depth at least two.

**Endpoint reduction.** Lean proves we can restrict the test to $N=X$. A shift in the cutoff affects only sites divisible by a prime between the thresholds. For comparable scales, the reciprocal mass in this band vanishes by the Chebyshev bound. Much smaller endpoints cost little by length. The one-site estimate compares the two empirical centers. For each fixed pool the resulting change in energy from changing cutoff $X$ to $N$ is $o(X)$. A small tolerance at scale $N$ absorbs the fixed factor $B$. This argument works for all finite shapes and all positive integer depths.

## The arithmetic that changes at offset one

If $q>r$ and $c=\gcd(qt+1,rt+1)$, then
$$
 q(rt+1)-r(qt+1)=q-r,\qquad c\mid q-r.
$$
Set $j=(q-r)/c$ and $x=r(qt+1)/c$. Then $x+j=q(rt+1)/c$. For sufficiently large $X$ all the multiplications and exact divisions by these fixed or bounded factors preserve smoothness. This produces the same two scores at $x,x+j$ with the original center. The map into $(j,x)$ is injective for fixed $q,r$. Across different multiplier pairs an edge can repeat, so the sums must retain multiplicities.

More generally, for offsets $h,k$ a common label divides $qk-rh$. When that determinant is nonzero and both cross-products are below the cutoff in the appropriate power sense, no forbidden prime can occur on both sides. At zero the determinant vanishes. The earlier LongWheel package proves that the normalized energy at zero stays bounded away from zero.

For the fixed test $N=X$, the arguments run through $X+1$. Each has at most one distinct forbidden prime: two different primes above $\sqrt X$ would have product greater than $X+1$. When both sites fail, their labels are distinct once $X\ge\max(q^2,r^2)$. A pair $(p,s)$ gives at most one start because $ps>X$ and both slopes are units on their respective circles. This is where the arithmetic rules out the shared-label obstruction. It does not by itself control how many different pairs occur.

## A finite upper bound for close labels

Write $qt+1=pa$ and $rt+1=sb$. For a positive integer $J$ count only pairs with $b|s-p|\le J$, where the vertical bars denote absolute value. If
$$
 2qJ+q+r\le X,
$$
the number of these ordered label pairs is at most $3J(1+\log J)$.

To see the mechanism, $p$ divides $q b(s-p)+r-q$ by the determinant identity. The latter integer cannot vanish, since otherwise $q$ divides the distinct prime $r$. Its absolute value is at most $X$. Two different candidate primes $p$ for the same $(b,s-p)$ would have product greater than $X$, a contradiction. In Lean this is implemented with two nonnegative congruent quantities to avoid signed subtraction. There are at most $2\lfloor J/b\rfloor+1$ choices at cofactor $b$, and $b\le J$ since the gap is nonzero. Summing over $b$ proves the bound.

A separate absolute-width version eliminates $|s-p|\le H(X)$ whenever $(H(X)+1)^2=o(X)$. For a **relative** width take $J=\lfloor X/(1+\log X)^2\rfloor$. All pairs satisfying
$$
 2|p-s|(1+\log X)^2\le s
$$
are counted above since $sb\le X+1$. For fixed $q,r$ the size condition eventually holds, and the bound is $o(X)$. Summation over a fixed finite pool preserves this conclusion. These gaps are differences of the forbidden prime labels, distinct from the transformed additive lag $j$.

\newpage

### A control that breaks unrestricted recovery

At $X=1500$, $q=19$, $r=5$, two different starts give the same code.

| $t$ | $qt+1$ | $rt+1$ | $(p,s)$ | $(b,s-p)$ |
|---:|---:|---:|---:|---:|
| 69 | 1312 | 346 | $(41,173)$ | $(2,132)$ |
| 77 | 1464 | 386 | $(61,193)$ | $(2,132)$ |

Here $19\cdot2\cdot132+5-19=5002=2\cdot41\cdot61$. Both candidates exceed $\sqrt{1500}$. The size condition fails. The example rules out simply extending the injectivity proof to the remaining region.

## What remains to be proved

Let $T_{qr}=\lfloor X/\max(q,r)\rfloor$. For $q\ne r$, count ordered, distinct primes $p,s$ in $(\sqrt X,X+1]$ for which there exists a shared $1\le t\le T_{qr}$ with $p\mid qt+1$ and $s\mid rt+1$. Call that number $C_{qr}$. Let $C^{\rm far}_{qr}$ retain only $2|p-s|(1+\log X)^2>s$. Finally set
$$
 \beta_X=\frac{1}{X}\sum_{\sqrt X<p\le X\,;\ p\ \mathrm{prime}}\lfloor X/p\rfloor
         = 1-\rho_X.
$$
The diagonal $q=r$ in the squared row sum costs at most $MX$. The errors from the two marginal counts add up to $o_P(X)$ by the single-site law. Removing the close labels costs another $o_P(X)$. Thus if
$$
 D_{\rm far}(X,P)=\sum_{q\ne r\in P}\big(C^{\rm far}_{qr}-T_{qr}\beta_X^2\big),
$$
then $E(X,X)=D_{\rm far}(X,P)+\text{diagonal}+o_P(X)$. Importantly the entire comparison term is retained. The lower side for the original count follows from nonnegativity of the square. The needed upper side is
$$
 \boxed{D_{\rm far}(X,P)\le\delta M^2 X\quad\text{eventually}.}
$$
The quantifiers on $A,B,R,\delta,P$ are exactly those on page 1, after reducing to the full endpoint. **Lean proves that this upper estimate, FarUpper, is equivalent to the requested fixed test. It does not prove FarUpper.** An ordinary adjacent-pair theorem would not by itself supply this count on the required sparse congruence classes.

\newpage

## Exact arithmetic checks

For $X=49,\ldots,180$ the tests independently enumerate the ordered prime pairs by solving the two congruences and by scanning all eligible starts, for the six ordered multiplier pairs from 3, 5 and 7. The counts agree. The script also checks the determinant identity and the signed covariance accounting.

For a second test use $P=\{3,5,7,11,13\}$, $L=2$, $N=X$. The last three columns are divided by $M^2 X$. The raw column includes all distinct occupied labels. The marginal correction is the difference between the energy and the sum of the diagonal and raw columns. Values below are rounded after exact arithmetic.

| $X$ | Occupied | Energy | Diagonal | Raw |
|---:|---:|---:|---:|---:|
| 1,024 | 766 | 0.333610 | 0.279575 | 0.087361 |
| 16,384 | 14,404 | 0.298809 | 0.262339 | 0.053761 |
| 262,144 | 240,818 | 0.278852 | 0.257727 | 0.035193 |
| 1,048,576 | 981,496 | 0.271999 | 0.255631 | 0.028583 |

These finite values do not establish an asymptotic estimate. A fixed pool retains a diagonal contribution. The proposed law permits choosing a different fixed pool for each tolerance. The code tests an integer-width variant of the strip lemma, while the Lean proof uses the natural logarithm.

## What generalizes

Multiplying a whole offset set $S$ by a fixed $d>0$ preserves every score at inputs scaled by $d$ once $d^L\le X$. Restricting the larger square sum to those inputs gives $E_S(X,N)\le E_{dS}(X,dN)$. Consequently proving the fixed test at **any one fixed positive singleton** would imply it at one. For LongWheelLaw it suffices to prove the full-endpoint bound for one fixed positive dilation of each finite positive shape at each depth. This works because the dilation is fixed before the scale tends to infinity. An almost-all statement may still miss every fixed dilation.

**Next experiment.** Keep the original common start. Separate a candidate by the cofactor $b$ and the signed gap $e$. For larger $|qbe+r-q|$, bound the simultaneous occurrence of a prime divisor $p>\sqrt X$ and a prime $p+e>\sqrt X$ with $p+e$ yielding the correct integer start. The required target is an upper estimate with the original comparison term and multiplicities.

## Provenance

Justin Dehorty's Number Rosette construction supplies the prime-circle coordinates and exact multiplication rule. The starting point is the preserved LongWheel file. The determinant move is informed by the [joint Dickman arithmetic graph](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/JointDickman/Amplification/ArithGraph.lean) in the pinned frontier archive and the private determinant side investigation. The counting arguments and Lean work were developed with OpenAI Codex. No external solution module is imported. Related work on smooth populations, the determinant audit and the governor statistics addresses different estimates. No claim of priority or publication is made.
