# NEXUS-Z · Technical review edition

**Fernando Zavala Zuloaga and ChatGPT** · 31 December 2026

[Technical PDF](NEXUS-Z-Technical.pdf) · [LaTeX entry point](main.tex) · [Reader’s edition](../v2/NEXUS-Z-v2.pdf) · [Original technical paper](../NEXUS-Z.pdf)

The first page proposes a single question for review. Once the weighted absolute mass is finite, how close can the real part of the candidate zero come to the mass exponent? The [kernel calculation](kernel.tex) gives a sharp constant for general measurable signals, including equality of the exponents. The [counterexamples](boundary.tex) explain why the mass at the arithmetic threshold is a separate issue.

## What the verification covers

The [existing Lean check](../v2/lean-ci-excerpt.txt) covers the reduction and its application to the one-sided arithmetic input. It uses the strict-gap constant. The geometric argument and simultaneous twist selection come from the pinned external development. The [review of the geometry](geometric.tex) and [review of the twist estimate](selection.tex) trace those sources.

The improved energy bound, the [positive-part criterion](positive.tex) and the [concrete Mellin projection](projection.tex) are mathematical arguments for review. The published Lean check does not cover either addition. The Lean window theorem assumes a projected identity. The accumulated-mean route to the Dirichlet conclusion is independent of that window.

## Reproducing the paper

Build from a checkout containing the whole paper directory. The manuscript shares the original figures, mass argument, final Dirichlet argument and generated concordance with the first edition.

~~~bash
make -C paper/technical pdf
~~~

This uses Tectonic with BibTeX support. To rerun the new checks with Python 3 and mpmath 1.3.0, use the following commands from the repository root.

~~~bash
python3 -m pip install mpmath==1.3.0
make -C paper/technical check
~~~

Compare the rational ratios and numerical tolerances with [kernel-results.txt](kernel-results.txt). The tests integrate the squared primitive directly, compare with exact rational values and check a complex example with a deliberately incorrect conjugation. They are numerical diagnostics.

[check_kernel.wl](check_kernel.wl) is supplied for a separate symbolic replay with Wolfram Language. Its output is unverified. The [seven earlier Wolfram runs](../wolfram-replay.txt) concern the original experiments. See the [verification instructions](../README.md) for the Lean builds and the earlier numerical audits.
