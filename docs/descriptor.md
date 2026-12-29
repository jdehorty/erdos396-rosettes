# What remains for a full Rosette descriptor

The goal is a proof of the same [witness theorem](../proof/Rosette396.lean#L26) whose only external library is Mathlib. All mathematical hypotheses are already discharged in the complete proof. The independence question concerns how H1 is proved.

## The exact replacement

At depth L ≥ 2 and cutoff X, mark a positive m if each prime p dividing m satisfies pᴸ ≤ X. Write F for the indicator and ρ for its average over 1 through X. Both depend on X. On the Number Rosette for a forbidden prime, the rejected position is zero. Multiplication by an allowed multiplier permutes those circles and preserves zero.

[H1](../proof/NumberRosette/Law.lean#L12) requires the following for every fixed finite family of forms aᵢn+bᵢ with positive natural slopes, nonnegative intercepts and distinct roots. On every moving closed interval I of natural numbers ending at most at 2X eventually,

    Σ_{n in I} ∏ᵢ F(aᵢn+bᵢ) = |I| ρʳ + o(X),

where r counts the forms. The error is normalized by X even for short intervals. The empirical fraction need not be replaced by a conjectural limit.

The current [H1 entry point](../proof/NumberRosette/Result.lean) uses the transfer adapted from Vojdanovski, arithmetic progression results and a prime estimate supplied through [PrimeCircle](../proof/PrimeCircle/Discharged.lean). The bundled Dirichlet nonvanishing theorem is a proved dependency. It is not an unproved axiom. Removing an import alone would leave its mathematical role unresolved.

[H2](../proof/RosetteExcess.lean#L28) assumes this law at one chosen depth with (k+1)(L+1)/2^(L−1) < 1. It uses overlapping prime-multiplier families, sector counts and a summable error across sixth-power bands. [The application](../proof/Rosette396.lean#L14) chooses L = 4k+6. A proof only at those depths would suffice for the application if wired in directly. It would leave the all-depth H1 assertion open.

## Why the averaged theorem falls short

[almost_affine](../independent/averaged/RosetteAffine.lean#L2448) bounds the number of exceptional intercept tuples by εXʳ eventually for each fixed error threshold and bounded slope range. A specific tuple such as (0,1) can be exceptional at every X. The bit of information we need is precisely the value at that prescribed tuple. The first test case uses L = 2 and the two integers n and n+1.

## Independent lines of attack

| Project | Established | Missing inference |
|---|---|---|
| [Averaged law](../independent/averaged/README.md) | Single forms, arbitrary bounded slopes and almost all intercept tuples | Control prescribed offsets |
| [Whole families](../independent/rows/README.md) | [PoolLaw equivalence](../independent/rows/LongWheel.lean#L3558), [totient equivalence](../independent/rows/Certificate.lean#L75) and [sufficiency of NearLaw](../independent/rows/Local.lean#L81) | Prove the required signed row estimates for each fixed pattern. The logarithmic-gap selection is written mathematics |
| [Offset one](../independent/fixed/README.md) | Determinant transformation, cutoff comparison and [far-pair reduction](../independent/fixed/GapStrip.lean#L484) | The upper estimate for distinct large prime labels |
| [Joint readings](../independent/joint/README.md) | Cancellation for a centered logarithmic reading | Recover the actual binary smoothness decisions. A fixed finite list of moment identities is insufficient in the control model |
| [Higher moments](../independent/moments/FarMoments.lean#L301) | Equivalent moment test at offset one and [restricted growing-order bound](../independent/moments/Growing.lean#L9) | Control the remaining long products and prove the full moment bound. The hypotheses of each restriction matter |

For example, let S be a finite set of positive offsets and W(m) = ∏_{h∈S} F(m+h). The nearby-prime route asks for a one-sided upper bound on the following signed sum, with q and r distinct primes and q < r.

    Σ_{1 ≤ t ≤ floor(N/r)} (W(qt) − ρ^|S|)(W(rt) − ρ^|S|) ≤ η X/q.

The [written selection argument](../independent/rows/README.md) allows restricting to r−q ≤ C log q. Fix L, S, a bound N ≤ BX and the endpoint rule N(X). For every C, η > 0 the estimate should hold for all sufficiently large such prime pairs, then sufficiently large X depending on the pair. Multipliers share the same t. Moving the two readings independently would change the problem. The factor gcd(qt+1,rt+1) divides r−q, which constrains shared factors but leaves distinct large factors unresolved.

## Completion check

1. Establish H1 at the original quantifiers or isolate a sufficient restricted law and label the restricted result explicitly.
2. Build the new application in a Mathlib-only project. Reconcile the duplicated definitions in the exploratory files before combining imports. Reuse the existing H2 and keep both divisibility conclusions.
3. Audit the complete import graph and theorem axioms. Replay against only the permitted imports. Preserve the current analytic proof as a reference until this succeeds.

## Frequency

The conjecture that length-r product witnesses have limiting density c₁ʳ, with c₁ the one-term density near 0.11424, is separate. Neither a single witness per length nor a positive lower density proves this identity. The exact law is unnecessary for either version of the existence proof.
