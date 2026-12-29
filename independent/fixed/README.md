# Number Rosettes at fixed offset one

Private research package, 29 December 2026. Read Guide.pdf first.

**Partial result.** The fixed energy upper bound remains open. ShiftOne.far_iff proves its equivalence to FarUpper, a one-sided estimate on pairs of distinct large prime labels. It does not prove FarUpper. The previous complete proof of Erdős 396 via an external analytic H1 proof is separate.

## Lean map

All new declarations are under ShiftOne. Both multiplier rows are evaluated at the same integer input. The comparison is in the order of limits in the original PoolLaw.

- ShiftOne.lean begins with the preserved LongWheel.lean source. The new development starts after line 4619. carry_edge and edge_sum prove the determinant transfer, retaining multiplicities by indexing each multiplier pair separately. excludes and unique_input remove the common-prime obstruction and establish uniqueness of the input for two distinct labels. exact_deviation and clean give the centered pair decomposition.
- reduce_endpoints proves Fixed S L ↔ Full S L at every positive depth. Full uses N=X. physical and raw describe the pair count using only divisibility conditions, primality and an explicit comparison. lower_side controls the lower direction. fixed_iff gives the equivalence for the upper direction. scale_energy, one_from_any and ray_test transfer from a fixed dilation back to the original offsets.
- GapStrip.lean proves the finite arithmetic separation and counting bounds. thin_vanish removes gaps o(√X). close_small and remove_close remove an additional relative-width region. far_iff gives the exact outstanding estimate, with the original comparison term.
- Adjacent.lean verifies that a proof for even one fixed positive singleton at depth two would imply the adjacent law on every fixed arithmetic progression, and gives the resulting limit for the earlier prime-pair count. The hypothesis in adjacent_from_seats is explicit.

## Checks

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The only external import is Mathlib. Logs in verify/ record compilation, axiom reports, and leanchecker replay of each of the three modules against its imports. Mathlib itself was taken from a prepared cache. The source audit compares the embedded original and verifies the starting package digest. The direct count and independent congruence enumeration in tests.py are finite checks. A deliberately out-of-range example verifies the limitation of the recovery argument.

Run sh replay.sh in an extracted copy with Elan, Git, Perl shasum and Python 3. Set LEAN_PATH to the pinned Mathlib environment to use existing dependencies. The local verification used the cached environment. The fresh network download path was not tested.

## Credit and scope

Justin Dehorty's Number Rosette framework and the existing LongWheel proof supply the prime-circle model, multiplication rule, one-site estimates and pooling argument. OpenAI Codex developed this formalization with the user. The determinant identity follows the arithmetic graph in the OpenAI joint Dickman work and the related private side investigation. The linked paper and Lean source are identified in Guide.md. No outside solution theorem is imported. The other chats' logarithmically weighted, smooth-population and governor-pair estimates are not treated as the unweighted estimate here. No publication or priority claim is intended.
