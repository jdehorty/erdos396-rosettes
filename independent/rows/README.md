# H1 through nearby prime multipliers
Private Number Rosette research · 29 December 2026

**H1 remains open in this development.** The main result here is a reduction. To control an arbitrary family it suffices to handle two copies of a positive-offset pattern whose prime multipliers differ by at most a constant times their logarithm. The two copies are evaluated at the same integer. Comparisons between far-apart multipliers can all be discarded. The constant is allowed to depend on the error tolerance. No uniformity in the observation scale across prime pairs is required.

The reduction to disjoint groups is Lean-checked. The extra selection by logarithmic gaps below is a written argument. The arithmetic estimate for those groups remains to be proved. There is no claim of priority.

## Which H1?

For a fixed natural L ≥ 2 write F(m) = 1 if m is positive and every prime p dividing m satisfies pᴸ ≤ X, and 0 otherwise. Let ρ be the mean of F on 1,…,X. Both change with X. For every fixed finite family of forms aᵢ n + bᵢ with positive integer slopes, nonnegative integer intercepts and distinct roots, H1 asks for the sum of their products of indicators on any moving integer interval [lo,hi] with hi eventually ≤ 2X to be its cardinality times ρ to the family size, up to o(X). See [the exact target](LongWheel.lean#L524). No independent smooth-number theorem is assumed in the reductions.

## What changed

For finite positive offsets S put W(m) = ∏_{h∈S} F(m+h), c = ρ^|S|. For a prime set P, M = ∑_{q∈P} 1/q. With endpoint N ≤ BX define

    z_q(t) = 1_{qt ≤ N} (W(qt) − c)
    R_P(t) = ∑_{q∈P} z_q(t),        D(P) = ∑_{t=1}^N |R_P(t)|.

A common core t keeps the shifts on their real positions. The sign is retained inside each row. With the same admissible pools as PoolLaw, H1 is equivalent to being able to attain D(P) ≤ δ M X eventually, for any δ > 0 and arbitrarily large M. P is chosen before X. All its primes exceed B and lie in one residue class modulo a given A > 0. The statement allows any prescribed N(X) eventually bounded by BX. See [AbsLaw](Rows.lean#L10), [sufficiency](Rows.lean#L187) and [equivalence](Rows.lean#L234).

The earlier square-sum proof loses information between rows. Cauchy–Schwarz still gives this absolute test from that proof in the necessary direction. In the other direction the original multiplier incidence argument already ends at D(P), so one can stop before squaring. The crucial advantage is subadditivity over disjoint sets of prime labels. The change costs no cross-group terms at all.

### A small-circle reading

For n > 0 let Z(n) be the sum of Euler's totient φ(d) over divisors d of n all of whose prime factors satisfy pᴸ ≤ X, divided by n. Put Z(0)=0. It is the fraction of positions in the cyclic group of order n whose additive order has only allowed prime factors. If n is smooth, the sum is n. If a forbidden p divides n, every allowed divisor divides n/p. The sum is then at most n/p.

For X=100 and L=2, the divisors of 12 have totients summing to 12. At 132=12×11 only divisors of 12 survive. The readings are 1 and 1/11. These are shares of allowed positions, computed using divisor orders.

For K ≥ 1 with Kᴸ ≤ X, replacing W by ∏ Z(m+h) changes it by at most 1/K, even for many sites. A failed word has at least one factor this small. The total row cost changes by at most

    (1/K) ∑_{q∈P} floor(N/q) ≤ MN/K.

Thus K can be fixed before choosing P. This is an equivalence for the whole of H1, with the original empirical center c retained. See [shares](Share.lean#L34) and [stability and certificate](Certificate.lean#L75). The representation alone does not prove that the row averages cancel. At X=100 the two readings for 12 and 132 illustrate the bound with K=10.

## The remaining local test

Here is a sufficient condition stated entirely in terms of real integer counts. Fix L, S, a positive integer B and any endpoint N(X) ≤ BX eventually. For every C > 0 and η > 0, ask that all sufficiently large primes q < r satisfying r−q ≤ C log q have, eventually in X,

    ∑_{1 ≤ t ≤ floor(N/r)} (W(qt)−c)(W(rt)−c) ≤ η X/q.       (*)

The observation threshold may depend on q and r. Only an upper bound is required. For S={1}, L=2, these are the exact binary smoothness tests at qt+1 and rt+1 with common cutoff √X. A proof solely for that singleton and depth would not establish general H1.

### Written proof that (*) suffices

Fix the parameters A, B, L, S, N, δ, R in [NearLaw](Local.lean#L41). Choose an integer m ≥ 2 with mδ² ≥ 4(B+1)². Put η = δ²/(8(B+1)). In the dyadic interval [2ʲ,2ʲ⁺¹) split the integers into consecutive bins of width D j (the last may be shorter), where D is a fixed integer greater than 2Am. Separate primes by residue modulo A inside every bin. In each class form disjoint groups of m primes, discarding the remainder of fewer than m. Each group has diameter ≤ D j ≤ (D/log 2) log q for its least prime q. Choose C = D/log 2 in (*). Discard finitely many initial intervals to ensure q > B and all required thresholds.

Through interval J the discarded reciprocal mass is at most a constant plus

    ∑_{j=1}^J Am (2ʲ/(Dj)+1) / 2ʲ ≤ (Am/D) log J + O(Am).

The total reciprocal prime mass up to 2ᴶ is at least log J − O(1). Indeed the finite Euler product of (1−1/p)⁻¹ over these primes is at least the harmonic sum through 2ᴶ by unique factorization. Taking logs, the terms of order at least two contribute at most ∑_{n≥2}1/(n(n−1)) = 1. Thus retained mass diverges. Some residue class has unbounded retained mass. Take finitely many whole groups from that class with mass > R. For each group Q in interval j, set Y=2ʲ. The right side of (*) is at most η X/Y. Finitely many thresholds on X can be met together. This gives NearLaw. The case B=0 is trivial since N is eventually zero.

### Even a sparse set of bad close pairs is allowed (written extension)

For fixed parameters B, N, S, L, C and η, call a prime pair bad if the inequality (*) fails for arbitrarily large X. Let E(J) be the sum of 1/q over bad pairs q < r ≤ 2ᴶ with r−q ≤ C log q, once per pair. It would suffice to establish liminf E(J)/log J = 0 for every such choice, instead of eventual absence of bad pairs. Before grouping, delete the smaller endpoint of every bad pair in the finite interval. The removed reciprocal mass is at most E(J). Along the good subsequence of J this still leaves unbounded mass after the bin and residue losses. The residue class may depend on the chosen finite pool. Each surviving comparison holds eventually and the finite maximum of the thresholds is allowed.

Equivalently, if H1 fails, some fixed pattern, endpoint rule, C and η must produce bad close pairs with **positive lower growth of this reciprocal sum relative to log J**. An isolated exceptional prime pair cannot block this method. This is a statement about pairs of multipliers. The original offset, such as 1, never moves.

### Lean-checked passage from NearLaw to H1

For Q in [Y,2Y), write n=|Q| and M_Q=∑1/q. By expansion the row energy is at most M_Q N + n² η X/Y. There are at most floor(N/Y) nonempty rows. Since n ≤ 2Y M_Q and nδ² ≥ 4(B+1)², the two terms together are at most δ² M_Q² Y X/(B+1). Cauchy–Schwarz within Q gives D(Q) ≤ δ M_Q X. Add the bounds over groups using the triangle inequality. See [local Cauchy–Schwarz and disjoint unions](Bands.lean) and [h1_of_near](Local.lean#L81). The Lean predicate pieces is closure under finite disjoint unions, expressed by its induction principle.

### Why this is a genuine remaining arithmetic question

Conversely H1 gives (*) for any fixed pair of distinct primes larger than every offset. The 2|S| roots are distinct because h/q = h′/r would force q to divide h. Apply H1 to both copies and each single copy on the common prefix, then expand the centered product. Consequently the written near-pair test is equivalent to H1. It reduces the range of pairs one must study, without guaranteeing the remaining estimates are easy.

A small multiplier gap gives gcd(qt+h,rt+h) dividing h(r−q). In particular once X is sufficiently large for the fixed pair, no forbidden prime can divide both. Different forbidden primes can still occur at the same t. The centered count of those coincidences is exactly what remains uncontrolled. Small determinant alone does not prove (*).

## Controls and reproducibility

[verify.py](verify.py) checks 67,311 divisor and product cases and uses exact rational arithmetic on all 75 qualifying pairs in [100,200) for C=1 at each reported X and offset set. The sample is a diagnostic, not a proof of (*). In the [results](tests.log) the signed mean at X=10⁶ is about 0.00702 for {1}, versus 0.37045 for the excluded {0}. At offset zero multiplication by a fixed allowed prime leaves smoothness invariant, so both rows contain exactly the same binary reading. The positive-offset argument cannot be extended by simply invoking dilation symmetry.

[LongWheel.lean](LongWheel.lean) is copied from the earlier private Number Rosette work by Justin Dehorty with Codex. Rows adapts its cancellation and affine transfer sections. The other four new files import this chain only. Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679 are pinned. In a fresh directory with that Mathlib cache, run `lake update`, `lake build Local`, `lake env leanchecker -v Rows Share Certificate Bands Local` and `python3 verify.py`. Local checks used the already compiled LongWheel import and the prepared Mathlib cache. No independent clean dependency rebuild is claimed.

Follow-up prompt: Prove or refute (*) for S={1}, L=2, q<r≤q+C log q. Preserve the binary readings at the same t. Exploit the small determinant r−q and allow the X threshold to depend on q,r. A weighted logarithmic covariance alone is insufficient.
