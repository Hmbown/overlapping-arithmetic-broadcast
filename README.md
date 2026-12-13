# Overlapping labels across a common split

December 13, 2026 · [Paper](split.pdf) · [Source](split.tex) · [Finite checks](check_split.py) · [Lean](lean-extension/Bridge.lean) · [Check output](split-checks.txt)

**AI-generated working preprint · No human peer review**

This is a follow-up to the [one-label preprint](https://github.com/Hmbown/arithmetic-broadcast/tree/2827ae8363c9b0d0a9f39ac617aa348de18ca548). The multi-label theorem is a written proof with a formalized matrix step. The paper makes no claim of priority.

## Result

Two groups of receivers can each know all the labels collectively, even when no receiver knows all of them. If this split is compatible with a family of pairwise compatible cuts, its wire lower bound survives both errors across the full precision range. A cut is compatible with the split if it equals the split or has a side contained in one of the two groups.

For fixed supports, let $D$ count the joint assignments. The approximation has a dyadic denominator dividing $2^b$, a possibly unbounded error divisible by $2^q$, and a Frobenius error at most $\epsilon\sqrt D$. The asymptotic statement takes $D\to\infty$, $\epsilon\to0$ and $b/q\to0$. For $D^{o(1)}$ networks in the sum, some network costs at least the cut certificate value minus $o(\log D)$.

The proof thins each alphabet and removes the low-rank contributions inside each group. It completes a square matrix on the surviving assignments using extra rows on each side. The integral reciprocals of the good diagonal coefficients allow the divisible perturbation to be removed modulo the maximal ideal. This avoids reducing the individual complex summands. For $b=0$ the sharp rank bound is $\sum_A r_A/D_A\ge1-\epsilon^2$. The script attains $7/8$ with three nonzero terms, both errors, and no common receiver.

## Examples to read first

- **Three labels and nine sites, pages 1 and 5.** Each pair shares a different site. The sharp price is $3+\sqrt3$ per triple of bits. The sum of half-perimeters gives $9/2$.
- **Three labels and an unbounded ratio, page 6.** Each site knows exactly two labels. For even $m$, the $2m$ by $3m$ grid costs $6m^2$ per triple against a hull sum of $(11+\sqrt5)m-6$. Fix the grid before taking the large-alphabet limit. The script constructs the matching Hamiltonian cycles and computes the hulls from the points.
- **Any fixed number of rows, page 7.** For equal bit counts, each label overlaps with neighboring labels. No optimal packing can orient all its positive cut sides disjointly.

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
