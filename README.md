<h1 align="center">
  <a href="https://rosettes.app/"><img src="docs/erdos-396.png" width="100%" alt="Beyond Erdős 396 · Number Rosettes · A formal proof in Lean 4. The Rosette of 396 has six groups of 66 dots."></a>
</h1>

<p align="center">
  <strong>Beyond Erdős 396</strong> · Governor runs, Fibonacci failures and a Lean 4 proof<br>
  <sub>Justin Dehorty · AI-assisted formalization with OpenAI Codex</sub>
</p>

<p align="center">
  <a href="https://rosettes.app/"><strong>Explore Rosettes</strong></a> &nbsp;·&nbsp;
  <a href="BeyondErdos396.lean"><strong>Read the proof</strong></a> &nbsp;·&nbsp;
  <a href="#the-first-100-trillion-integers"><strong>Survey</strong></a> &nbsp;·&nbsp;
  <a href="docs/descriptor.md"><strong>Open questions</strong></a> &nbsp;·&nbsp;
  <a href="docs/efficiency.md"><strong>Proof sizes</strong></a> &nbsp;·&nbsp;
  <a href="#reproduce-the-work"><strong>Reproduce</strong></a>
</p>

[Erdős Problem #396](https://www.erdosproblems.com/396) was recently resolved by [Elias](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5) ([proof summary](https://erdosproblems.ai/wiki/library/factorials_binomials/elias_2026_erdos_problem_396)). The part that caught my attention was how Elias produced arbitrarily long runs of consecutive governors and controlled the endpoint at the small primes. That was the missing step in my own approach.

I’ve been working on a Lean 4 proof through [Number Rosettes](https://rosettes.app/), a numeral system I invented while trying to understand the internal structure of those runs. The [complete proof](BeyondErdos396.lean) uses an analytic smoothness theorem. I’ve formalized the [carry transfer](proof/RosetteExcess.lean#L3744) using Mathlib alone. The [remaining challenge](docs/descriptor.md) is to do the same for smoothness at prescribed offsets. The averaged result allows a small set of exceptions, and that set could still include the pair $n,n+1$ at every scale.

With existence settled, two questions from my experiments still fascinate me. **How often do these runs continue? And why does the Fibonacci sequence appear when they fail?**

## The first 100 trillion integers

Write $B(n)=\binom{2n}{n}$, the middle entry of row $2n$ in Pascal’s triangle. A **governor** is a positive integer $m$ that divides $B(m)$. A **$k$-witness** is an endpoint $n>k$ for which the whole product $n(n-1)\cdots(n-k)$ divides $B(n)$. So the first row of the table, $k=1$, concerns pairs.

I spent roughly six months of compute surveying the first **100 trillion integers** with variations of the search algorithm I used for [OEIS A375077](https://oeis.org/A375077). I found about **12.27 trillion governors**, an empirical density of 0.1227.

The two columns I kept coming back to were $q_{k+1}$ and $e_k$. The first asks how often a governor window of length $k+1$ extends by one governor. The second measures how the number of verified witnesses changes when we require one more term.

| $k$ | $WT_k$ | $q_{k+1}$ | $e_k$ | $e_k/q_{k+1}$ | Failures | 95% bar on $e_k$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1.46T | 0.1174 | 0.1174 | 1.000 | 0 | <0.0001 |
| 2 | 171.4B | 0.1160 | 0.1159 | 0.999 | 6.74M | <0.0001 |
| 3 | 19.87B | 0.1152 | 0.1150 | 0.999 | 17.44M | <0.0001 |
| 4 | 2.29B | 0.1138 | 0.1137 | 0.999 | 4.33M | <0.0001 |
| 5 | 259.8M | 0.1140 | 0.1136 | 0.997 | 777.4K | <0.0001 |
| 6 | 29.52M | 0.1126 | 0.1121 | 0.996 | 185.3K | ± 0.0001 |
| 7 | 3.31M | 0.1123 | 0.1119 | 0.996 | 35.1K | ± 0.0003 |
| 8 | 370.2K | 0.1104 | 0.1091 | 0.989 | 5,325 | ± 0.0010 |
| 9 | 40.4K | 0.1077 | 0.1063 | 0.986 | 1,041 | ± 0.0030 |
| 10 | 4,294 | 0.0958 | 0.0948 | 0.989 | ≥ 172 | ± 0.0088 |

$WT_k$ counts verified witnesses inside governor runs, and $e_k=WT_{k+1}/WT_k$. Failures are the length-$(k+1)$ governor windows that fail the product test. K, M, B and T mean thousand, million, billion and trillion. The 95% bars describe binomial precision. The scan enumerated overlapping windows, so the observations are dependent.

The deeper counts were $WT_{11}=407$, $WT_{12}=41$ and $WT_{13}=4$. The histogram grouped runs of length 14 and above, so 172 is a lower bound in the final row. Rejoining the chunks restored about 1.39 million pairs without changing any rounded figure in the table.

The **zero** in the first row is exact. Every pair of consecutive governors passes the two-term product test. Add a third term and the first failures appear.

## The geometric law is open

From 1.46 trillion pairs down to about 40,400 ten-term witnesses, the two rates stay remarkably close. Through $k=9$, their ratio never falls below 0.986. But the two rates in the first row are conditional on already having a pair. If we start with a single governor, its observed continuation rate is 0.1191, slightly below the overall governor density of 0.1227.

Let $Q_L(N)$ count length-$L$ governor windows ending at or before $N$. Write $c_1\approx 0.1142$ for the limiting one-governor density. My conjecture is that for every fixed $L\ge 1$,

$$
Q_L(N)\sim c_1^L N
\qquad\text{and}\qquad
\frac{Q_{L+1}(N)}{Q_L(N)}\longrightarrow c_1.
$$

Even the first joint case, $L=2$, remains open in this work. Knowing that every governor pair passes the product test doesn’t tell us how often two governors occur next to each other.

## Fibonacci and the golden ratio hidden in the failures

Every number in these two rows is a governor. The first row also passes the product test. The second misses by exactly one factor of two.

![Number Rosettes of two consecutive triples. The run ending at 2,480 needs and supplies five twos. The run ending at 30,592 needs eight and supplies seven.](docs/governor-runs.png)

*Each Rosette contains exactly the number of dots printed below it. I scaled the pictures individually to make the internal structure visible. [Check the arithmetic](scripts/check_examples.py).*

Here’s the entry for 2 in each prime ledger.

| Run | Twos in the three terms | Product needs | Endpoint supplies | Result |
|:---|:---:|---:|---:|:---|
| 2,478–2,480 | 1 + 0 + 4 | 5 | 5 | Pass |
| 30,590–30,592 | 1 + 0 + 7 | 8 | 7 | Short by one |

The second endpoint, 30,592, is `111011110000000` in binary. Its seven trailing zeros account for the seven twos it contributes to the product. Its seven ones count the carries when we double it, which tells us how many twos the central binomial coefficient supplies. The extra two from 30,590 breaks the tie.

At the prime 2, the most vulnerable endpoints have as many binary ones as trailing zeros. Think of building such a number one bit at a time. A zero costs one place. A one costs two because it needs a matching trailing zero. Splitting the possibilities by their first bit gives the Fibonacci recurrence. Below $2^H$, exactly $F_{H-1}-1$ endpoints above 2 pass this binary failure screen for $H\ge 2$. The odd primes still have to be checked.

Now take **one** run of governors, as long as you like. Let $M(L)$ be the maximum number of overlapping length-$L$ windows that can fail within any such run. My separate Lean work gives a bound independent of the run’s length and location.

- At most one triple can fail. Four governors always contain a successful triple.
- Six governors guarantee a four-term witness. Across an entire run at most five four-term windows can fail.
- At length 18, at most 10,136 windows can fail. A run of 10,154 governors contains 10,137 windows, so at least one succeeds.

The combined contribution from odd primes grows at most on the scale of $(8/5)^L$. The binary count gives the larger exponential rate,

$$
\limsup_{L\to\infty}M(L)^{1/L}\leq\varphi=\frac{1+\sqrt5}{2}.
$$

**Does the bound reach the golden ratio?** Equality holds exactly when, for every $\varepsilon>0$ and arbitrarily large $h$, some run of at least $2^h$ governors contains an integer $m$ whose binary one-count satisfies $h\le s_2(m)\le(1+\varepsilon)h$.

What surprised me most is that a set of density zero can decide the answer. Removing every $m$ with $3s_2(m)\le4v_2(m)$, where $v_2(m)$ counts trailing zeros, preserves each fixed-length limiting frequency whenever it exists but pushes the worst-case growth rate strictly below $\varphi$. Even a proof of the geometric law would leave this question open.

*The survey and extremal results above are research context. The Lean packages in this repository cover the existence proof and the independent smoothness investigation.*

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

For any prime p, the proof puts n at its residue on each circle of size pʲ. A carry occurs exactly when doubling that position crosses the end of the circle. Counting those crossings gives the supply side of the ledger. The geometry also tells us how the readings move together when we change the endpoint.

## What this repository proves

[**Read the complete proof in one Lean file**](BeyondErdos396.lean). Start with the [smoothness theorem](BeyondErdos396.lean#L46), follow the [carry transfer](BeyondErdos396.lean#L3807), or skip to the [final deduction](BeyondErdos396.lean#L3850). The file imports Mathlib and three analytic modules whose sources and dependencies are in [proof/](proof/). The separate research projects are optional.

For every k ≥ 0, [NumberRosette396.witnesses](BeyondErdos396.lean#L3850) produces an n > k where the entire product n(n−1)…(n−k) divides B(n) and every term n−i divides its own B(n−i).

The [H1 smoothness law](docs/H1.pdf) supplies the distribution of integers with restricted prime factors. The [H2 carry transfer](proof/Guide.pdf) turns that information into a successful block. H2 uses Number Rosettes and Mathlib alone. The complete proof still uses external analytic machinery for H1. The [independent research projects](independent/) document exactly where that gap remains.

### What got shorter?

I used Number Rosettes to separate the lowest digit from the higher carries in [one submitted proof step](https://github.com/lefttosolve2/open-math-agents/pull/400812). With the same statement and imports, the [Left to Solve counter](https://github.com/lefttosolve2/open-math-agents/blob/7e862bfde694e03813c379030b984d981eda6aa3/tools/prooflen.py) measured 1,647 characters against the original 3,153. That’s **47.76% fewer counted characters for that step**.

The [standalone carry transfer](proof/RosetteExcess.lean) is 3,760 lines of Lean. The complete proof still depends on the analytic H1 development. The [fixed-cutoff reduction](independent/fixed/ShiftOne.lean#L5528) identifies a sufficient estimate for replacing it. Until we prove that estimate and build the result, we don’t know how long a Mathlib-only solution would be. [Proof sizes and counting methods](docs/efficiency.md)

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
| Complete Erdős 396 theorem | Proved | No | [erdos396](BeyondErdos396.lean#L3858) |
| Exact geometric frequency law | Open | Open | [Separate conjecture](docs/descriptor.md#frequency) |

## Reproduce the work

The [proof directory](proof/) contains the complete source package, including the local analytic dependency tree. Lean is pinned to 4.35.0 and Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679. Elan and Git are required for the Lean build. Allow substantial time, disk space and memory for a fresh build. Mathlib and its dependencies are fetched separately.

Run the offline integrity audit from the repository root with Python 3.11 or later.

```sh
python3 scripts/assemble.py --check
python3 scripts/audit.py
python3 scripts/check_examples.py
```

To build the single proof from the repository root and replay it against its imports, use the pinned toolchain through Elan.

```sh
lake exe cache get
lake build BeyondErdos396
lake env lean scripts/Replay.lean
```

The root project builds the combined proof by default. [The assembly script](scripts/assemble.py) reproduces it from the three archived entry modules. The script makes the empty-interval base case of [the telescoping sum](BeyondErdos396.lean#L2689) explicit because the combined imports change how Lean simplifies it. Run `python3 scripts/assemble.py` to regenerate the file. The combined proof declares the same theorems, so keep the two builds separate.

To reproduce the original modular build instead, use the archived project.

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

The [combined proof](BeyondErdos396.lean) compiled with Lean 4.35.0 on December 29, 2026. Its [52 axiom reports](docs/combined-lean.log) and [kernel replay](docs/combined-replay.log) cover the combined file against existing imports. The 4,042 supporting Lean sources matched the prepared dependency tree byte for byte. This check reused compiled dependencies.

The [application log](proof/checks/application.log) reports only propext, Classical.choice and Quot.sound. The saved replays cover [H2](proof/checks/replay.log) and the [application](proof/checks/replay-application.log) against imported objects. The [module inventory](proof/H1-Modules.tsv) covers the H1 sources. [GRH comparison](docs/grh-comparison.log) records the separate 794-module comparison. These historical records do not certify a clean rebuild of this checkout or replay of every dependency from an empty kernel.

## Credit and scope

The banner and run comparison use the [Number Rosettes](https://rosettes.app/) layout engine by Justin Dehorty, revision <code>b870e5e5ae1d</code>, with Bodoni Moda and IBM Plex typography. The fine circles and spokes in the banner are construction guides. OpenAI Codex assisted with proof development and formalization. Elias supplied an earlier solution of [Erdős 396](https://www.erdosproblems.com/396). [Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Inputs727.lean#L65-L76) extracted governor runs from Elias’s work. The joint witness does not establish first-solve priority. See [H1 sources and notices](proof/H1-Sources.md) and [H2 provenance](proof/README.md). Keep the third-party notices with the code. This private archive makes no publication or venue acceptance claim.
