---
title: "The Number Rosette proof of Excess"
subtitle: "A Lean-checked transfer for Erdős 396"
date: "28 December 2026 • Private research notes"
geometry: margin=0.92in
fontsize: 11pt
colorlinks: true
---

## What closed

Justin Dehorty’s Number Rosette construction tracks positions of an integer on prime-power circles and how multiplication changes those positions. In this proof a circle of size $p^a$ records the residue modulo $p^a$. A position in its upper half gives one carry when the integer is doubled. Lean checks the identity
$$
 v_p\binom{2m}{m} = \#\{a\ge1:2(m\bmod p^a)\ge p^a\}.
$$
Only finitely many levels can contribute. The transfer file imports Mathlib alone. It proves **Excess**, then **CoreGap**, then the single-depth implication **H2**. The separate application joins H2 to the earlier proof of the affine law H1.

### An example that rules out an easy argument

Start at 101 on the circle of size $101^2=10201$. The multipliers 3, 5 and 7 land at 303, 505 and 707. All three miss the upper half. A half-circle does not force half the selected multipliers into it on each row. The important step is to subtract the expected cost of the exact same smooth sample and then bound the aggregate error.

### The precise target

Fix $k\ge0$, $L\ge2$ and a scale $X$. Write $F_X(m)$ for the indicator of positive integers all of whose prime factors have $p^L\le X$. Let $S$ consist of $k<n\le X$ with $F_X(n-i)=1$ for every $0\le i\le k$. Set $B(n)=\binom{2n}{n}$. Let $U_i$ count those $n\in S$ where $n-i$ fails to divide $B(n-i)$. Let $V$ count those where some prime $p\le k$ has insufficient valuation in $B(n)$ for the product $n(n-1)\cdots(n-k)$. Write $c_L=(L+1)/2^{L-1}$.

Under the original affine law at this $L$, the exact proposition says that for every $\varepsilon>0$ there are arbitrarily large $X$ with
$$
 V+\sum_{i=0}^k(U_i-c_L|S|)\le\varepsilon X.
$$
No restriction $(k+1)c_L<1$ is required for this estimate. That restriction enters when extracting a witness. The law gives joint smooth counts for finite affine families of distinct roots, with main term given by the product of the single-site fractions. The proof does not presume that the fractions have a limit.

## 1. Remove the tails by counting digits

At any prime $p$, a base-$p$ digit at least $\lceil p/2\rceil$ forces a carry. If there are fewer than $R$ carries, at least one of $R$ disjoint blocks of $h$ digits contains no such digit. Fix the units digit and put the blocks above it. For each possible empty block the encoding keeps the high quotient, the intervening digits, and the $h$ digits inside the block. Lean proves this encoding is injective. Whenever $p^{Rh+1}\le X$, the number of weak inputs in a given residue class modulo $p$ is at most
$$
 \frac{2RX}{p}(2/3)^h.
$$

This handles fixed primes after bounding high valuations by the count of multiples. It also handles repeated prime factors by cutting off the convergent sum of $1/p^2$. To control all large depths together, put $d=\lfloor\log_p X\rfloor$. The cost of no carries at a multiple of $p$ is at most $2X(2/3)^{d-1}/p$. The proof charges it against the available logarithmic weight. The total weight is at most $X\log X$ because the distinct primes of each integer multiply to at most that integer. The factor $4(d+1)(2/3)^{d-1}$ tends to zero. This proves a uniform bound on the entire deep tail.

**Lean:** faded_card, weak_bound, deficit_sparse, overlap_small, repeat_sparse and deep_bound.

## 2. Keep one depth at a time

For each $p\mid m$ of depth $d$, write $M_p(m)$ for the indicator that levels 2 through $d$ all miss. Write $\alpha_d=2^{1-d}$. For $m\le X$,
$$
 \sum_{p\mid m,\ d\ge L}\alpha_d
 \le c_L\sum_{p\mid m}\frac{\log p}{\log X}\le c_L.
$$
Indeed $p^{d+1}>X$ and $(d+1)2^{1-d}$ decreases. The remaining signed score for a fixed depth and site is the smooth-window indicator times the sum of $M_p(m)-\alpha_d$ over divisors at that depth. There are at most $d+1$ of them. Bounding each fixed-depth sum above by $o(X)$ now suffices.

**Lean:** ring_budget, charge_total, site_bound and excess_of_layers.

## 3. Allow a number to appear on more than one row

The earlier draft assigned each site to its largest selected prime. The checked proof takes a different route. A site $m$ appears on the row $m=qt$ for every selected prime $q$ dividing it. Over a finite prime set $P$, the multiplicity $D(m)$ has mean close to $H=\sum_{q\in P}1/q$. The elementary second-moment bound is
$$
 \sum_{m\le X}D(m)^2\le X(H+H^2).
$$
This follows by counting multiples of each pair of distinct primes. For $X\ge 2|P|$, the squared deviation from $H$ sums to at most $2HX$. The signed score is bounded independently of $P$. A quadratic inequality controls the error in replacing the multiplicity by $H$.

Choose blocks $j^6<q\le(j+1)^6$. If each sufficiently large fixed block costs at most $C X/j^2$ for sufficiently large $X$, the total block cost stays bounded by a constant times $X$ while $H$ can be made arbitrarily large. Only finitely many blocks are fixed before $X$ grows. This proves the unweighted signed bound.

**Why the sixth powers?** A block has at most $63j^5$ possible multipliers. Each multiplier can use the same range $1\le n\le\lfloor X/(j+1)^6\rfloor-k-1$ with $t=n+k$, taking truncated subtraction in the naturals. Trimming costs at most $64X/j^7$ inputs per multiplier for large $X$. Their product is bounded by $4032X/j^2$. The same scale accommodates the next two estimates.

**Lean:** deg_mean, deg_sq, amp_bound, from_blocks, trim and rect_bound.

## 4. Separate the neighbors from the rotations

For $m=qt$, the smooth-window indicator factors as $F_X(t)Y_q(t)$, where $Y_q$ tests the other $k$ sites. The prime multiplier is above $k$ and fixed while $X$ grows. The neighbor roots are distinct since the signed fractions $(i-r)/q$, $r\ne i$, are reduced. The single-depth law gives every fixed joint monomial in the $Y_q$.

For $s=d-1$ circles, a lower-half word across all $q\le Q$ is determined by the cells cut at $a/(2q)$ on each coordinate. There are only polynomially many words in $Q$ at fixed depth. Expanding a finite exponential product using the joint monomials gives a bound valid even when the row chooses the most favorable word after all its neighbors are known. The Lean choices $z=1/j$ and threshold $64j^4$ leave the factor $\exp(-j^3)$ to absorb the library size. Either sign costs at most $66X/j^2$ for large $j$ and then large $X$.

The residual is purely geometric. For each $p$ of depth $d$ dividing $t$, bound the absolute difference between the number of multipliers missing on every circle and the number of multipliers times $2^{-s}$.

**Lean:** joint_law, tilt, ring_selector, selection_bound, factor_row, row_bound and excess_of_geometry.

## 5. Count the circle sectors exactly

For $t=pv$, consider the $s$ coordinates $v\bmod p^{a+1}$ divided by $p^{a+1}$, with $0\le a<s$. Split each coordinate into $B$ sectors. Given a sector, its leading digit has at most $\lfloor p/B\rfloor+2$ possibilities. Record the sector and the digit's offset from the smallest candidate. The sector code and these offsets recover $v$ modulo $p^s$. For a collection of $W$ sector words, the count is at most
$$
 W(\lfloor p/B\rfloor+2)^s.
$$
Apply the same bound to the complement. Dividing by $p^s$ and taking $p\to\infty$ proves convergence to $W/B^s$. This argument needs no independence assumption about the finite digit vectors.

For two distinct odd primes $q,r$, use $B=2qr$. Of those sectors, exactly $(qr+1)/2$ give two simultaneous misses. The residues modulo $2q$ and $2r$ must match in parity. Counting compatible pairs proves the formula. Over $s$ coordinates the limiting covariance is at most $s/(4qr)$.

The second moment over all multipliers therefore bounds the average absolute discrepancy over a complete turn by $5000(s+1)j^4$ for all sufficiently large $p$ at fixed $j,s$. The constants were chosen for proof simplicity.

**Lean:** occupancy, freq_limit, pairCells, pair_limit, pair_covariance, variance and average_diff.

## 6. Include the last incomplete turn

Write each multiple as $t=pv$ and record the quotient and residue of $v$ modulo $p^s$. One extra full turn covers the partial turn. The extra cost before multiplication by the discrepancy bound is at most $\sum_p p^s$ over the depth band.

For fixed $j$, eventually $\log p\ge j^6$ throughout the band. Let $y$ be its largest prime when nonempty. Mathlib's elementary Chebyshev bound gives
$$
 j^6\sum_p p^s\le y^s\sum_{p\le y}\log p
 \le (\log 4)y^{s+1}\le (\log 4)X.
$$
The complete-turn contribution is bounded by double-counting the at most $d+1$ prime divisors at depth $d$ per input. Both contributions have scale $X/j^6$ before the $j^4$ discrepancy cost, so the required $X/j^2$ bound follows.

**Lean:** turn_bound, ends_small, count_band, geometry and excess.

## From Excess to Erdős 396

The lower density of smooth windows is positive by the earlier Number Rosette packing estimate and the affine law. If $(k+1)c_L<1$, choose the error smaller than the resulting positive margin. Then $V+\sum_i U_i<|S|$. A window survives. For primes above $k$ at most one site contributes and its carries survive the shift to the endpoint. Smaller primes are covered by $V$.

The separate application takes $L=4k+6$ and supplies the earlier H1 theorem. It gives both the falling-factorial divisibility and every individual divisibility in the same window. H1 retains its analytic dependencies. This is a private verification record, with no claim of publication priority.

**Credit.** The Number Rosette framework is Justin Dehorty's. The earlier notes credit Davis and Codex for prime dilation and Rahil Banthia for the ordinary affine-law strategy. Brice Pouly's work was part of the earlier analytic comparison. OpenAI Codex developed the formalization with the user. The transfer uses standard Mathlib results, including the binomial valuation formula, divergence of the prime reciprocal sum and Chebyshev's bound. See the companion source record for H1 dependencies.
