# Erdős 396 through Number Rosettes

Private research archive · Justin Dehorty · 29 December 2026

**The existence theorem is proved in Lean.** The remaining research question is whether Number Rosettes and Mathlib alone can supply the exact smoothness law H1. The carry transfer H2 already meets that standard.

[Complete Lean proof](proof/Rosette396.lean) · [H1 guide](docs/H1.pdf) · [H2 guide](proof/Guide.pdf) · [Full Rosette descriptor](docs/descriptor.md) · [Proof sizes and comparisons](docs/efficiency.md)

Write B(n) = C(2n,n). A governor is a positive m dividing B(m). The theorem [NumberRosette396.witnesses](proof/Rosette396.lean#L26) says that for every k ≥ 0 there is an n > k for which both statements hold.

1. The entire product n(n−1)…(n−k) divides B(n).
2. Every n−i, for 0 ≤ i ≤ k, divides its own B(n−i).

The second condition alone can miss a shortage of repeated primes in the product. For example, 30,590 through 30,592 are governors. Their product needs eight factors of two, while B(30,592) supplies seven. The transfer controls both tests at the same endpoint.

## Proof status

“Mathlib only” allows the local Number Rosette lemmas and Mathlib. A proved implication can still require an input. In particular, H2 takes the smoothness law at one depth as a premise. The complete application supplies that premise from a separately formalized analytic proof.

| Component | Lean status | Mathlib only | Source |
|---|---|---|---|
| Number Rosette arithmetic | Proved | Yes | [Cap folds](proof/RosetteExcess.lean#L55) |
| Carry geometry | Proved | Yes | [Supply and valuation](proof/RosetteExcess.lean#L333) |
| Core decomposition | Proved | Yes | [Unique split](proof/RosetteExcess.lean#L197) and [count invariance](proof/RosetteExcess.lean#L545) |
| Excess | Proved under the stated law | Yes | [Estimate](proof/RosetteExcess.lean#L1925) and [proof](proof/RosetteExcess.lean#L3742) |
| CoreGap | Proved under the stated law and depth bound | Yes | [Definition](proof/RosetteExcess.lean#L566) and [proof](proof/RosetteExcess.lean#L3743) |
| H2 transfer | Proved | Yes | [rosetteH2](proof/RosetteExcess.lean#L3744) |
| H1 smoothness law | Proved | No | [smooth_affine](proof/NumberRosette/Result.lean#L30) |
| Averaged H1 | Proved | Yes | [almost_affine](independent/averaged/RosetteAffine.lean#L2448) |
| Complete Erdős 396 theorem | Proved | No | [erdos396](proof/Rosette396.lean#L34) |
| Exact geometric frequency law | Open | Open | [Separate conjecture](docs/descriptor.md#frequency) |

## Reproduce the work

The [proof directory](proof/) contains the complete source package, including the local analytic dependency tree. Lean is pinned to 4.35.0 and Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679. Elan and Git are required for the Lean build. Allow substantial time, disk space and memory for a fresh build. Mathlib and its dependencies are fetched separately.

Run the offline integrity audit from the repository root with Python 3.11 or later.

```sh
python3 scripts/audit.py
```

To build the theorem and replay its two final modules against their imports, run the supplied script in a working copy. The script fetches dependencies if needed.

```sh
cd proof
sh verify.sh
```

The projects in [independent](independent/) are separate Lake roots. They reuse some declaration names. Build them separately to avoid collisions. For example, from the repository root run the following for the averaged theorem.

```sh
cd independent/averaged
sh verify.sh
```

The [application log](proof/checks/application.log) reports only propext, Classical.choice and Quot.sound. The saved replays cover [H2](proof/checks/replay.log) and the [application](proof/checks/replay-application.log) against imported objects. The [module inventory](proof/H1-Modules.tsv) covers the H1 sources. [GRH comparison](docs/grh-comparison.log) records the separate 794-module comparison. These historical records do not certify a clean rebuild of this checkout or replay of every dependency from an empty kernel.

## Credit and scope

Number Rosettes are Justin Dehorty’s construction. OpenAI Codex assisted with proof development and formalization. Elias supplied an earlier solution of [Erdős 396](https://www.erdosproblems.com/396). [Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Inputs727.lean#L65-L76) extracted governor runs from Elias’s work. The joint witness does not establish first-solve priority. See [H1 sources and notices](proof/H1-Sources.md) and [H2 provenance](proof/README.md). Keep the third-party notices with the code. This private archive makes no publication or venue acceptance claim.
