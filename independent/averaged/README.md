# H1 research • 28 December 2026

**Partial solution.** The exact H1 declaration is in RosetteAffine.lean. No theorem in this package claims it for every prescribed tuple of offsets. The earlier full proof with analytic dependencies is separate and is not imported.

Read Guide.pdf for the arithmetic, quantifiers and the remaining obstruction. The main checked results are in namespace RosetteSieve.

- single_site proves the full one-form law, including moving endpoints.
- window_bound and h1_iff isolate the signed discrepancy from combined prime periods longer than the observation cap. LongWheelLaw is **not proved**.
- Pair.finite_identity and Pair.adjacent_iff identify an exact prime-pair problem at depth two. Pair.required checks that it is necessary for H1.
- all_waves proves uniform cancellation of single-site centered Fourier sums. It even permits selecting a subset of the forbidden circles.
- weighted_families and almost_affine prove product laws for all but a vanishing fraction of the intercept tuples. The number of forms and the slope bound are fixed. The interval and positive slopes may vary. The first bound admits a bounded weight independent of the tuple. The second includes a possible input zero.

The standalone file incorporates local Number Rosette sources for Wheel, Spokes, Center, Count, Drift, parts of Slices, and prime-weight estimates from RosetteExcess, followed by the new results. No external analytic project or GRH proof is used in this Lean file. It imports only Mathlib.

## Replay

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Run `shasum -a 256 -c SHA256SUMS` before changing files. With Elan, Git and Python 3, run `sh verify.sh` to build and replay. If LEAN_PATH is set it must point to the pinned Mathlib environment and its dependencies. The local checks used existing Mathlib objects. The clean-download path was not tested.

The file was compiled as a single module and replayed with leanchecker against its imports. All reported theorems use only propext, Classical.choice and Quot.sound. No full replay of the standard library or Mathlib was attempted. The exact tests use no outside Python dependencies.

Private research package. No publication or external submission.
