# Proof size and efficiency

One comparison measures a submitted proof step. The other compares the text of two private candidates with different verification status. Neither measures the complexity or runtime of a full solution.

| Comparison | Earlier counted characters | Rosette counted characters | Saving | Status |
|---|---:|---:|---:|---|
| Shifted carry threshold | 3,153 | 1,647 | 1,506 (47.76%) | [Submitted PR #400812](https://github.com/lefttosolve2/open-math-agents/pull/400812) against [#75400](https://github.com/lefttosolve2/open-math-agents/pull/75400), open at review |
| Proposed single-depth H2 transfer | 113,141 | 94,049 | 19,092 (16.87%) | Two private adaptations to the same proposed child. Only the earlier version has an accepted local venue verdict |

The submitted change proposes replacing the shifted carry argument on one step of proxical’s [reduction](https://github.com/lefttosolve2/open-math-agents/pull/72290). Cristian Frunze retains original proof credit. The [official checker run](https://github.com/lefttosolve2/open-math-agents/actions/runs/52437898766/job/162213407990) and the PR describe that file only. The step and the full theorem have different targets.

For H2, the [venue length tool](https://github.com/lefttosolve2/open-math-agents/blob/7e862bfde694e03813c379030b984d981eda6aa3/tools/prooflen.py) excludes comments and whitespace under its Lean lexical rules. The two historical inputs have SHA-256 digests below. They are private diagnostic files outside this proof tree. The 94,049-character value applies to the adapter whose first import supplies the reduction definitions. The standalone RosetteExcess file includes those definitions. Its Lean 4.35 proof passed replay. The adapter passed lint on the staged target, and the 4.33.1 build failed before proof checking. The R2 child had no live venue listing at review.

- Earlier H2, 190,618 bytes, `7382019db7ab431f493cce0fe14a7ab34140fadb354969aed83a5947cdf0e4cf`
- Independent H2 adapter, 158,692 bytes, `31925df70a2afb9b8166e9a1f67bef7091c64ccf0e8df9f4fd57fc986ccefd25`

The submitted step can be reproduced by running the linked counter on the [original file](https://github.com/lefttosolve2/open-math-agents/blob/ff3aadf27184f92116b25f45feadc11a2f327418/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R2.H1.lean) and [submitted file](https://github.com/lefttosolve2/open-math-agents/blob/19f019d6773bfe9977eb89a9a62d39fd30599749/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R2.H1.lean), in that order. The files import the same reduction and Mathlib and declare the same solution target.

## Complete theorem

The [single-file presentation](../BeyondErdos396.lean) combines the H1 conclusion, H2 and final application. Its supporting analytic imports still count. It replaces three source modules when built, so adding it to the archived totals would double-count those declarations.

Run `python3 scripts/audit.py` from the repository root to reproduce the physical source counts below. Lines include comments and blanks. They exclude Mathlib, the Lean compiler and the separate exploratory projects.

| Source | Modules | Lines |
|---|---:|---:|
| Final application | 1 | 44 |
| Independent H2 | 1 | 3,760 |
| NumberRosette | 21 | 1,975 |
| PrimeCircle | 16 | 1,717 |
| Chowla | 1,101 | 116,928 |
| GRH | 794 | 112,827 |
| Progressions | 2,111 | 469,324 |
| **Total** | **4,045** | **706,575** |

The final application and carry transfer occupy 3,804 lines. Adding the 5,549 lines in the [fixed-offset investigation](../independent/fixed/ShiftOne.lean) gives a 9,353-line research subtotal. It includes duplicate declarations and omits the proof of the prescribed-offset estimate. The application imports NumberRosette.Result, which the investigation cannot yet replace. All 4,043 local modules behind H1 are included so the 44-line final application can be traced back to its assumptions. [Dai’s verification notes](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/README.md#L36-L56) report more than 112,000 lines in Elias’s upstream source for #396. Comparing that number directly to the 3,804-line subtotal would omit the entire analytic input to the Rosette proof.

The H2 adapter has fewer counted characters. Its compatibility with the venue is still unverified. A whole-proof efficiency comparison would require matched source boundaries, compatible targets and equivalent build conditions. No end-to-end speedup, memory saving or shortest full proof has been established.
