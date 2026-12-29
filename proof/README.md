# The Number Rosette proof of Excess

Private Lean research package, 28 December 2026. Read Guide.pdf for the proof strategy. No external submission or priority claim is implied.

## Verified statements

RosetteExcess.lean imports only Mathlib. The central declarations are Core396.excess, Core396.coreGap and Core396.rosetteH2, at lines 3742–3747. None takes a further error bound, discrepancy estimate or unproved carry theorem as an argument. The affine law at the given depth is a premise inside the original propositions. The end of the file prints their types and axioms.

The mathematical input to H2 is exactly the original single-depth affine smoothness law. The theorem applies to every k and L satisfying the threshold. Its result is one endpoint that works for the entire falling factorial and each separate term. The standalone file does not itself prove the affine law.

The separate full package adds Rosette396.lean. It supplies the law from NumberRosette.Result and proves NumberRosette396.witnesses and NumberRosette396.erdos396 for every natural k without a hypothesis. H1 retains the analytic dependencies described in H1-Sources.md in that package. Neither build imports Application.OldH2. The proof of Excess uses no Banthia or Pouly modules. This statement about dependencies does not imply historical independence.

## What to inspect

* The unchanged target definitions are H2 at line 28, CoreGap at 566 and Excess at 1925. The files in checks record comparisons with the previous definitions.
* The signed loss bound reduces to fixed-depth estimates at line 2515. The prime-block argument starts in the section Amp. The bounds on short groups, adaptive selection and digit geometry are assembled at lines 3223 and 3709.
* Mathlib supplies standard arithmetic, finite sets, analysis, the prime reciprocal divergence theorem, Chebyshev estimates and the binomial valuation formula. The Number Rosette construction is Justin Dehorty's. OpenAI Codex developed the formalization with the user. The earlier hollow-fold definitions are drawn from the user's rosette-lab. The earlier Rosette packing, word library, two-circle cell count and finite carry lemmas are integrated into the proof. The earlier notes credit Davis and Codex for prime dilation and Rahil Banthia for the ordinary affine-law strategy. Brice Pouly's result was studied in designing the separate analytic input.

## Reproduction and limits

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. With Elan, Git and network access, run sh verify.sh from an extracted copy. The full package requires substantial resources for a rebuild of the earlier H1 proof. To verify the packaged files before building, run shasum -a 256 -c SHA256SUMS.

The local verification used the installed pinned Lean toolchain and existing dependency builds. A fresh compilation of RosetteExcess.lean succeeded with a search path limited to Lean, Mathlib and its dependencies plus the output directory. The application used existing H1 objects. Lean's leanchecker replayed the new declarations in both modules against their imported environments. This is a module replay. A full fresh replay of every imported declaration and a from-scratch build of the bundled H1 tree were not performed in this run.

The reported axioms are propext, Classical.choice and Quot.sound. There are no sorry, admit, native_decide or new axiom declarations in the two new files. The earlier analytic source tree is bundled only with the full version, with source hashes for its 4,043 local modules reachable from NumberRosette.Result. Review third-party notices and the private research material before any distribution.
