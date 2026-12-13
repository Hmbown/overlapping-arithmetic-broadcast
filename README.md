# How much does it cost to share overlapping labels?

[Read the eight-page paper](split.pdf) · [See the grid example](split.pdf#page=6) · [LaTeX](split.tex) · [Lean](lean-extension/Bridge.lean) · [Checks](split-checks.txt)

*Overlapping labels across a common split* · AI-generated working preprint · December 13, 2026 · No human peer review

Imagine 600 sites on a grid. There are three independent strings of bits, called **1**, **2** and **3**. Each site needs exactly two strings. Everyone who gets string 1 must agree on its value, and likewise for strings 2 and 3.

| Sites | What they receive |
|---|---|
| 200 in block A (lower left) | 1 and 2 |
| 200 in block B (lower right) | 1 and 3 |
| 200 in block C (top strip) | 2 and 3 |

No site sees all three. Can the overlap let us build the three patterns together more cheaply than building them separately?

**On this grid, no.** For three strings of length $n$, building the patterns separately costs about $600n$. Even if we add together many different wiring diagrams and allow two kinds of error, at least one diagram must cost $600n$ to leading order. The earlier geometric lower bound guarantees only about $126.36n$. The difference shows how much cost the perimeter calculation misses.

## What does a wire mean here?

This is a question about **tensor complexity**. Think of a huge table with one entry for every possible choice of values at the sites. The entry is 1 if all copies of each string agree, and 0 otherwise. We want to build this table from smaller tables that enforce agreement between pairs of sites.

A wire carrying one bit of such agreement costs the distance between its endpoints. A site can mix its local entries by a linear map. We can also add the outputs of several networks, so unwanted entries can cancel. The price we study is the cost of the **most expensive network in the sum**. This model measures the resources needed to build a tensor. It makes no prediction about elapsed time on a computer network.

## Which earlier question does this answer?

[OpenAI’s *Arithmetic tensor geometry*, Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L275-L299) already treats products of shared labels. In the plane its bound counts half the perimeter around each label’s receivers. Adding hundreds of receivers **inside** those outlines can leave the bound unchanged. How much additional cost can we prove when the wiring must still reach those receivers?

Our [one-label paper](https://github.com/Hmbown/arithmetic-broadcast) answered that question when everyone shares one string. Every cut separating the sites in two then separates copies of the same string. With overlapping labels, a cut can separate copies of 1 and 2 while leaving 3 entirely on one side. The old proof cannot charge all three strings to that cut.

**The extension counts exactly which labels cross each cut.** It works across the full precision range when there is a *common split*. Color the grid like a chessboard. The black sites collectively have all three strings, and so do the white sites. Each group can identify a complete assignment even though no individual receiver can. The proof uses this fact to compare the two groups.

## Where 600 comes from

In the [20 by 30 grid](split.pdf#page=6) each of the 600 sites needs two bits per triple, and its nearest neighbor is one unit away. Counting one cut around each site with weight one half gives $600\times 2/2=600$. The difficult step is showing that this count survives cancellation across networks. For the matching upper bound, each label’s 400 receivers admit a unit-edge cycle. [Vrana and Christandl’s conversion theorem](https://arxiv.org/pdf/1603.03964#page=3) gives a leading cost of 200 per label.

The gap grows as we compare larger grids. We first fix each grid and let the string length grow. [The geometry paper](https://github.com/Hmbown/geometric-broadcast-costs) explains why a gap already occurs with one label. Here it persists with three different groups of receivers and no common recipient.

## How far does the theorem go?

- **Allowed errors.** One error has small total squared magnitude relative to the target. The other can be huge, but each entry must be divisible by a specified power of two. The theorem allows both at once.
- **Cuts.** The cuts used to count cost must be compatible with one another and with the common split. Two cuts are compatible if some side of one misses some side of the other. [Section 7](split.pdf#page=7) shows why dropping this condition is difficult.
- **Other examples.** [Nine sites](split.pdf#page=5) cost $3+\sqrt{3}$ per triple, compared with a perimeter bound of $9/2$. [The row example](split.pdf#page=7) shows why optimal counting can require nested cuts.

### Precise statement

Fix the sites and receiver sets. Write $D$ for the number of joint assignments, $D_A$ for the number of assignments of the labels crossing cut $A$, and $y_A$ for its weight. Weights are feasible when their sum over cuts separating any pair of sites is at most that pair’s distance. For $D^{o(1)}$ networks, the leading lower bound on the largest cost is

$$
\max_j c_j \ge \sum_A y_A \log_2 D_A - o(\log D).
$$

The sum of outputs has denominator dividing $2^b$. The divisible error lies in $2^q\mathbb Z$ entrywise, and the Frobenius error is at most $\epsilon\sqrt D$. Take $D\to\infty$, $\epsilon\to0$ and $b/q\to0$. If $q/\log D\to\infty$, the common split can be omitted while the cuts remain pairwise compatible. [Theorem 1](split.pdf#page=2) gives the underlying rank inequality.

## Review and scope

Hunter Bown directed the Dynamicism research project. AI systems produced the mathematics, writing and code. An independent Claude CLI session using Fable 5.2 reviewed the earlier LaTeX draft with tools disabled. It recommended minor revisions before sharing a working draft. It did not inspect the references or the Lean file. A separate AI reading also flagged the need to state the cost regime explicitly.

The revision adds an appendix proving the projector and compression steps, specifies the limiting regime and the cost of the most expensive network, and clarifies the use of the asymptotic extraction rate. A single label already gives an unbounded gap on grids. Section 6 shows how it persists with three overlapping labels and no common receiver. The revised text has no independent sign-off.

See [the one-label paper](https://github.com/Hmbown/arithmetic-broadcast), [the geometric classification](https://github.com/Hmbown/geometric-broadcast-costs) and [the planar comparison in Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L275-L299).

## Verification

Run from this directory with Python 3.10 or newer. The geometry, thinning, small ranks and binary quotients use exact arithmetic. Only the final printed decimal hull values use a floating-point square root.

~~~sh
python3 -I -S check_split.py
pdflatex -halt-on-error split.tex
pdflatex -halt-on-error split.tex
~~~

The source uses a standard TeX Live installation with TikZ. To verify the matrix step using elan, Lake and the pinned dependencies, run

~~~sh
(cd lean-extension && lake exe cache get)
bash lean-extension/check-bridge.sh
~~~

Alternatively set LEAN_PROJECT to a matching Lake project with built dependencies. A matching local dependency cache was used for this release. The release of the one-label proof pins the same Lean 4.34.1 and Mathlib revision. The runner uses a fresh output directory, compiles with warnings as errors and replays the module with leanchecker. The check covers **ArithmeticBroadcast.Bridge.rectangular_bound** given the completed maps, their invertible reductions, and integral diagonal reciprocals. The construction of the maps, restriction estimate, high-precision argument for unequal cut dimensions, and asymptotic conclusion still require the paper proof.

## What remains

The split is sufficient. For arbitrary supports the high-precision argument still applies when $q/\log D\to\infty$. The full-range result can also ignore labels totaling $o(\log D)$ bits. Two questions remain distinct.

1. With both errors, small moduli and no compatible common split, can the normalized rank bound still be proved? Three pair labels on a triangle defeat the coloring requirement. Their network cost is known from the planar bound. The narrower unresolved target here is the rank inequality for sums assigned to different cuts.
2. Can one recover the unrestricted cut-cover price when optimal dual cuts cross? On two triangular supports in the same unit square, compatible packings give at most 3 and crossing cuts give $2+\sqrt2$. This rules out a simple uncrossing reduction.
