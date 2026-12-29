<h1 align="center">
  <a href="https://rosettes.app/"><img src="docs/erdos-396.png" width="100%" alt="Number Rosettes · Erdős 396 · A formal proof in Lean 4. The Rosette of 396 has six groups of 66 dots."></a>
</h1>

<p align="center">
  A Number Rosette implementation of <a href="https://www.erdosproblems.com/396">Erdős Problem #396</a> in Lean 4<br>
  <sub>Justin Dehorty · AI-assisted formalization with OpenAI Codex</sub>
</p>

<p align="center">
  <a href="https://rosettes.app/"><strong>Explore Rosettes</strong></a> &nbsp;·&nbsp;
  <a href="proof/Rosette396.lean"><strong>Read the proof</strong></a> &nbsp;·&nbsp;
  <a href="docs/descriptor.md"><strong>Open questions</strong></a> &nbsp;·&nbsp;
  <a href="docs/efficiency.md"><strong>Proof sizes</strong></a> &nbsp;·&nbsp;
  <a href="#reproduce-the-work"><strong>Reproduce</strong></a>
</p>

## Why I invented Number Rosettes

I wanted to understand what was happening inside runs of consecutive integers while I was searching for witnesses to Erdős #396. I could get a computer to tell me which runs worked. What I wanted to *see* was why a run could pass every individual divisibility test and still fall short by a single factor of two.

I kept a **prime ledger** for each candidate. For every prime, I recorded how many copies the product needed and how many the central binomial coefficient supplied. I started looking for symmetries in those ledgers. Which ones were shared by a whole run? What changed at the precise integer where the run broke?

I loved [Brent Yorgey’s factorization diagrams](https://mathlesstraveled.com/2012/10/05/factorization-diagrams/). They make the factors of a composite number visible at a glance. But I spent a lot of time looking at primes, and for that particular job I kept running into the same problem. Cover the labels on the top row below and try to tell 53, 59 and 61 apart.

![Top row shows 53, 59 and 61 dots on similar rings. Below, the same primes form four, two and six groups around a central dot.](docs/rings.png)

*From my [Number Rosettes paper](https://doi.org/10.5281/zenodo.24490947). [Original figure](https://github.com/jdehorty/number-rosettes/blob/1b42d23c4c664b27933db45cc552779d84fef270/paper/figures/rings.pdf) · [Figure license](docs/rings-LICENSE)*

What if I put one dot in the center and let the remaining dots tell me about the prime?

For 53, that leaves 52 dots in four groups of 13. For 59, it leaves 58 in two groups of 29. For 61, it leaves 60 in six groups of 10. Apply the same rules inside each group and the numbers start to look very different. Each picture still contains exactly as many dots as the integer it represents.

The banner uses the same rule. Its 396 dots form six groups of 66. Look inside each group and you’ll find six smaller groups of 11.

That was the idea behind [Number Rosettes](https://rosettes.app/), the numeral system I developed in November 2026 around the internal symmetries of integers.

## From mathematical eye candy to proof

What surprised me was how useful the same representation became when I started doing AI-assisted mathematics. A picture gives me a way to ask a question. Lean makes me say precisely what survives a rotation, what gets counted twice, and what I can actually prove.

By December 29, 2026, I had more than 40 [merged contributions](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+is%3Amerged+author%3Ajdehorty) across proofs, reductions and formalizations on [Left to Solve](https://lefttosolve.com/a/jdehorty). One of my favorites was [Will Jagy’s 2014 conjecture](https://mathoverflow.net/questions/185469) about which integers a quadratic form plus a cubic can represent. I worked on the final missing direction, the construction. Could we represent **every** integer outside the predicted Lucas-number exceptions? My [merged proof](https://github.com/lefttosolve2/open-math-agents/pull/385524) builds on the earlier obstruction and reduction work. [Left to Solve](https://lefttosolve.com/p/mo-185469) rated the problem 88/100 and accepted the Lean proof. Community review of the formal statement was still pending at that date.

I also used Rosettes to formalize known density results for [Pell numbers](https://github.com/lefttosolve2/open-math-agents/pull/340848) and the [3-Fibonacci sequence](https://github.com/lefttosolve2/open-math-agents/pull/344733). In the Pell problem, I could replace two moving points with one measurement of their relative position. A zero occurs when the points meet.

## Back to the run that missed by one

[Elias settled the existence question](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5). The question that led me to invent Rosettes still interested me. What distinguishes a run of governors from a successful witness?

Write **B(n) = C(2n,n)**, the middle entry of row 2n in Pascal’s triangle. A **governor** is a positive integer m that divides B(m). A **witness** is an endpoint n where the product of the entire block divides B(n).

Every number in these two rows is a governor. The first row also passes the product test. The second misses by exactly one factor of two.

![Number Rosettes of two consecutive triples. The run ending at 2,480 needs and supplies five twos. The run ending at 30,592 needs eight and supplies seven.](docs/governor-runs.png)

*Each Rosette contains exactly the number of dots printed below it. I scaled the pictures individually to make the internal structure visible. [Check the arithmetic](scripts/check_examples.py).*

Here’s the entry for 2 in each prime ledger.

| Run | Twos in the three terms | Product needs | Endpoint supplies | Result |
|:---|:---:|---:|---:|:---|
| 2,478–2,480 | 1 + 0 + 4 | 5 | 5 | Pass |
| 30,590–30,592 | 1 + 0 + 7 | 8 | 7 | Short by one |

The second endpoint, 30,592, is `111011110000000` in binary. Its seven trailing zeros account for the seven twos it contributes to the product. Its seven ones count the carries when we double it, which tells us how many twos the central binomial coefficient supplies. The extra two from 30,590 breaks the tie.

For any prime p, the proof puts n at its residue on each circle of size pʲ. A carry occurs exactly when doubling that position crosses the end of the circle. Counting those crossings gives the supply side of the ledger. The geometry also tells us how the readings move together when we change the endpoint.

That change of perspective let me shorten [one submitted carry step](https://github.com/lefttosolve2/open-math-agents/pull/400812) from 3,153 to 1,647 counted characters, **a 47.76% reduction**. The separate private H2 implementation measured **16.87% shorter** on the same proposed transfer target. Both figures measure proof length. [The comparison](docs/efficiency.md) explains what was counted and why neither percentage applies to the full theorem or its runtime.

## What this repository proves

For every k ≥ 0, [NumberRosette396.witnesses](proof/Rosette396.lean#L26) produces an n > k where the entire product n(n−1)…(n−k) divides B(n) and every term n−i divides its own B(n−i).

The [H1 smoothness law](docs/H1.pdf) supplies the distribution of integers with restricted prime factors. The [H2 carry transfer](proof/Guide.pdf) turns that information into a successful block. H2 uses Number Rosettes and Mathlib alone. The complete proof still uses external analytic machinery for H1. The [independent research projects](independent/) document exactly where that gap remains.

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
python3 scripts/check_examples.py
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

Some archived verification scripts write to the original evidence paths. In particular, running [the joint check](independent/joint/verify.sh) in place replaces two tracked logs. To preserve the recorded hashes, export that project from the current commit and run it in a temporary directory.

```sh
workdir=$(mktemp -d)
git archive HEAD independent/joint | tar -x -C "$workdir"
(cd "$workdir/independent/joint" && sh verify.sh)
```

The [application log](proof/checks/application.log) reports only propext, Classical.choice and Quot.sound. The saved replays cover [H2](proof/checks/replay.log) and the [application](proof/checks/replay-application.log) against imported objects. The [module inventory](proof/H1-Modules.tsv) covers the H1 sources. [GRH comparison](docs/grh-comparison.log) records the separate 794-module comparison. These historical records do not certify a clean rebuild of this checkout or replay of every dependency from an empty kernel.

## Credit and scope

The banner and run comparison use the [Number Rosettes](https://rosettes.app/) layout engine by Justin Dehorty, revision <code>b870e5e5ae1d</code>, with Bodoni Moda and IBM Plex typography. The fine circles and spokes in the banner are construction guides. OpenAI Codex assisted with proof development and formalization. Elias supplied an earlier solution of [Erdős 396](https://www.erdosproblems.com/396). [Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Inputs727.lean#L65-L76) extracted governor runs from Elias’s work. The joint witness does not establish first-solve priority. See [H1 sources and notices](proof/H1-Sources.md) and [H2 provenance](proof/README.md). Keep the third-party notices with the code. This private archive makes no publication or venue acceptance claim.
