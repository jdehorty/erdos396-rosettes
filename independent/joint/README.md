# Joint determinant audit at offset one

Private side investigation, 29 December 2026. Read Joint.pdf first. Moments.md gives a separate proof of the limitation of fixed-degree moment tests, and an explicit sufficient approximation tolerance.

The binary signed upper estimate remains open. This work proves cancellation of a two-endpoint logarithmic readout, uniformly for all the original lag thresholds and permitted prefixes. It is not a proof of PoolLaw.

## Lean scope

JointAudit.lean imports Mathlib only. It includes the unchanged LongWheel.lean base, the finite short-lag count and boundary estimate from the prior determinant-side audit, and the new joint calculations. It does not import other research projects.

- Joint.pair_bound at line 4941 is the signed two-circle estimate on each arithmetic progression. The small-prime set removes factors of the two slopes and their difference.
- Joint.one_tail at line 5055 takes the limit without changing either endpoint. Joint.cancel at line 5092 sums over a fixed pool.
- Joint.strip_joint at line 5107 removes a bounded multiple of that centered product from the actual signed sum at cost o(X) for fixed P. The Lean sum includes each q>r occurrence once. Double it for the off-diagonal cross-term of the square.
- The large-prime transfer, thin-region estimate, probability controls, and moment approximation in the notes are paper arguments. The earlier short-lag growing-pool sieve remains on paper as well. None of those conclusions is an extra premise to the Lean results above.

The older research notes supplied the residue-circle factoring, combinatorial inversion, and determinant construction. The framework is Justin Dehorty's Number Rosettes. The [archived joint Dickman arithmetic graph](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/JointDickman/Amplification/ArithGraph.lean) motivated the edge reindexing.

## Verification

Run `shasum -a 256 -c SHA256SUMS` first. The Lean replay uses `sh verify.sh` in an extracted copy. Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The locally tested route used LEAN_PATH set to the prepared Mathlib environment. The Lake dependency download path is untested. Leanchecker replayed this module against its imports; a fresh replay of all Mathlib declarations was not run.

Run `python3 controls.py` and `python3 stress.py` (NumPy) for the diagnostics. The latter prints oriented occurrences, counts above the unit log mass (before doubling), the empirical failure rate and normalized contributions. The headers lean_channel and big_centered denote the small-prime readout and the centered large-prime mass. They can differ appreciably at finite scales. The copied control replaces both scores by the same centered large-label reading at the common input. It retains the true lag masks but is not an admissible labeling. All sums after beta in the output are doubled and divided by M²X. Signed and absolute contributions are separate diagnostics. Floating point is used for logarithms and printed decimal values.
