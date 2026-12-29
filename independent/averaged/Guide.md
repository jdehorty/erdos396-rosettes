---
title: "Which prime circles still matter?"
subtitle: "A Mathlib-only reduction and an averaged affine law for Number Rosettes"
date: "Private research notes • 28 December 2026"
geometry: margin=0.93in
fontsize: 11pt
colorlinks: true
---

## The smallest unresolved example

At $X=100$ and depth $L=2$, reject an integer if it hits zero on a prime circle larger than 10. Each positive integer through 100 can hit at most one of these circles. There are 54 rejected integers and 46 accepted ones. Among the 99 pairs $n,n+1$, 28 pairs have **both** positions rejected and 19 have both accepted. The main term for the latter count is $99(0.46)^2=20.9484$.

For example, $77,78$ hit zero on circles 11 and 13 respectively. The joint position repeats every $11\times13=143$ steps. There is room for only one occurrence through 100. In the opposite order, $65,66$ hit 13 and 11. Both orders matter.

Now let $X$ vary. Put
$$
 P_X=\{p\le X:p\text{ prime},\ p^2>X\},\qquad
 B_X=\sum_{p\in P_X}\lfloor X/p\rfloor.
$$
Count the ordered pairs $(p,q)\in P_X^2$ for which there is a start $1\le n<X$ with $p\mid n$ and $q\mid n+1$. Call the count $J_X$. Equal primes are impossible and each distinct pair has at most one start, because $pq>X$. With $\rho_X=1-B_X/X$, $A_X$ the number of two-success starts and $b_X$ the indicator that $X$ itself fails, the checked identity is
$$
 A_X-(X-1)\rho_X^2=J_X-B_X^2/X+b_X-1+\rho_X^2.
$$
Thus the adjacent case with these endpoints is equivalent to
$$
 (J_X-B_X^2/X)/X\longrightarrow0.
$$
This particular limit remains open **in the Mathlib-only development**. The earlier proof with outside analytic dependencies implies it. The equivalence does not turn the pair case into a proof for all families.

**Lean.** See Pair.one_seat, Pair.finite_identity, Pair.adjacent_iff and Pair.required. The identity is exact for every positive $X$.

## The general reduction

For a fixed depth $L$, let $F_X(m)$ equal one for positive $m$ whose prime divisors satisfy $p^L\le X$, and zero otherwise. The original H1 statement uses the actual density $\rho_X$ through $X$. For a finite family $a_i n+b_i$ with positive slopes, nonnegative offsets and distinct roots, write $\Delta$ for its joint count on an interval in $[0,2X]$ minus the interval size times $\rho_X^r$, where $r$ is the number of forms. H1 asks for $\Delta/X\to0$ for every such fixed family and every pair of moving endpoints.

### Separate the periods that fit

Take $C=2(1+\max_i a_i)+\max_i b_i$ with empty maxima zero, and $M=CX$. For sufficiently large $X$ each forbidden prime exceeds all slopes and all cross-products $a_i b_j$. If two distinct sites hit zero on the same prime circle then that prime divides their nonzero determinant. The chosen size precludes this.

Expand the first form by inclusion-exclusion over sets of forbidden primes, keeping each set's product at most $M$. Pass only the unused prime circles to the next site. A selected prime cannot hit a second site on the same branch. Each time a new set is chosen, the Chinese remainder theorem combines its conditions with the previous ones. A completed choice has a product $D$ and prescribes one residue class modulo $D$.

Let $K$ be the number of positive starts in the interval. At each completed choice with $D>M$, record the actual number of starts minus $K/D$, with sign $(-1)^u$ where $u$ is the total number of selected primes. The actual count is zero or one. Let $R$ be the signed sum of these terms. In the source, beyond computes this sum recursively. The possible start at zero is treated separately.

**Checked estimate.** With $t=\log X/L$ and a constant $A$ determined by the slopes, offsets, family size and depth,
$$
 |\Delta-R|\le 3+A X/t.
$$
The estimate is uniform over the endpoints once the explicit size conditions in window_bound hold. In particular H1 is equivalent to $R/X\to0$ for all the prescribed families. A one-site selection never exceeds $M$, which gives the fully checked single-site case.

### Why the short-period error is small

Each individual rounding error is at most one. Summing a unit error over all possible tuples would be too expensive. At an intermediate product $D$, only sets with product through $M/D$ can still finish inside the bound. The earlier Rosette packing estimate gives a count bounded by one plus a constant times $M/(Dt)$. In the recursion the total reciprocal mass of choices is bounded by $2L+2$. Deleting the primes already used also costs little. Each active set contains at most $2L$ primes, and a selection containing a given prime injects into the remaining selections by deleting that prime, contributing its reciprocal as a factor. The proof tracks these errors through every level.

**Lean.** State.step, Frame.erase_cost, short_count, state_bound, window_bound, small_error, single_site and h1_iff. LongWheelLaw is an explicit open proposition. Its truth is not assumed by the averaged theorem.

## A separate unconditional result for almost all intercepts

Fix $L,A,r$ and any $\delta,\varepsilon>0$. For all sufficiently large $X$, choose any $r$ positive slopes bounded by $A$ and any interval with upper endpoint at most $2X$. Among all $X^r$ ordered intercept tuples $b_i\in\{0,\ldots,X-1\}$, at most $\varepsilon X^r$ have $|\Delta|\ge\delta X$. The threshold for $X$ is uniform in the slopes and endpoints. The exceptional set may depend on them. A weighted version even permits an arbitrary bounded real companion chosen before the intercept tuple.

1. **Multiply the input.** A multiplier $q$ with $q^L\le X$ permutes each forbidden circle and fixes zero. Hence it preserves the centered bit. Weighting an input by how many primes in a fixed set divide it lets us move from single starts to arrays of multiples. The first two moments of this weight, and divergence of the prime reciprocal sum, control the cost of removing it.
2. **Test every wave.** For $|z|=1$, inspect the sum of the centered bit times $z^n$. When some small power $z^q$ is within a fixed constant divided by $X$ of 1, sum along classes modulo $q$ using the Rosette progression estimate and summation by parts. Otherwise distinct prime multipliers give separated geometric progressions. Their cross-terms are small. The two cases give a uniform $o(X)$ bound over the entire circle.
3. **Count bad translations.** Finite Fourier inversion and the squared-norm identity bound the sum of squared correlations with any fixed bounded companion. A positive fraction of translations cannot have macroscopic error. To avoid circular wrap-around, place observations on a longer circle of size $(2A+1)X$. A selected-prime mask preserves the original cutoff exactly and the two empirical centers approach each other.
4. **Remove one site at a time.** Freeze all other intercepts and place their product in the companion. The one-site translation estimate bounds the number of choices of the remaining intercept that are bad. Induction and summation over the frozen tuples give the stated bound.

**Lean.** all_waves, link_power, almost_every_shift, common_offsets, weighted_families and almost_affine.

### Why this still leaves a real gap

For two unit slopes, every fixed difference $b_2-b_1=1$ accounts for only $X-1$ of the $X^2$ tuples. An exceptional set of size $o(X^2)$ could contain all of them.

There is also a check on the tempting inference from uniform wave cancellation alone. Start with polynomials $P_0=Q_0=1$. Recursively set $P'=P+z^NQ$, $Q'=P-z^NQ$, where $N$ is the current length. On the unit circle $|P|^2+|Q|^2=2N$ by induction. Duplicate every sign of $P$, giving the polynomial $(1+z)P(z^2)$. Its maximum divided by $2N$ is at most $\sqrt{2/N}$. Yet the adjacent sign product average tends to $1/2$. There are $N$ equal within-pair products and the cross-pair sum is $\pm1$, since the two original lag-one sums cancel after each doubling. This is the classical Rudin–Shapiro construction with duplicated signs. It is a control, not a counterexample to H1. It does not impose the Rosette multiplication rule.

## Scope and credit

Justin Dehorty's Number Rosette framework supplies the prime-circle test, multiplication action and wheel packing. The file includes the user's earlier finite wheel and progression work, the elementary prime amplification from the Excess project and new reductions and estimates developed with OpenAI Codex. Its sole import is Mathlib. The comparison uses ordinary inclusion-exclusion, the Chinese remainder theorem, a prime-dilation argument and discrete Fourier analysis. No claim of priority is made. The finite tests and the control paragraph are separate from the Lean theorems.

**Next target.** Prove cancellation for the actual occupied ordered prime pairs at shift one, keeping the condition $n<X$ in the same term as both divisibility tests. A bound averaged over the difference of the offsets would miss this target.
