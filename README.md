# NEXUS-Z II · The accumulated mean and Dirichlet GRH

**Authors of NEXUS-Z: Fernando Zavala Zuloaga and ChatGPT**

[Reader’s edition · v2](paper/v2/NEXUS-Z-v2.pdf) · [Technical review draft](paper/technical/NEXUS-Z-Technical.pdf) · [Original paper · v1](paper/NEXUS-Z.pdf) · [LaTeX and verification guide](paper/README.md) · [Proof in English](docs/mean.md) · [Lean verification](paper/v2/lean-ci-excerpt.txt) · [Independent checks](Audit/II/README.md) · [Sources and authors](SOURCES.md)

**New to the problem?** Start with the first two pages of the [reader’s edition](paper/v2/NEXUS-Z-v2.pdf). A hypothetical zero and a bound on a prime sum give incompatible predictions for the same average. Follow one prime through the calculation, then try explaining the argument to a classmate using the questions on page 10. Pages 11–12 connect the explanation to the formal proof.

**Reviewing the mathematics?** The [technical draft](paper/technical/NEXUS-Z-Technical.pdf) opens with a one-page brief. It asks whether the energy estimate needs a strict gap once finite weighted mass is given. The [sharp constant](paper/technical/kernel.tex), [positive-part criterion](paper/technical/positive.tex) and [concrete window calculation](paper/technical/projection.tex) are paper arguments beyond the archived Lean verification. The [source guide](paper/technical/README.md) separates those results from the checked reduction.

The central result is a **conditional reduction**. A one-sided estimate for a twisted prime remainder implies that every zero of a Dirichlet L-function in the open critical strip has real part one half. The proof uses auxiliary arithmetic from the pinned readable edition of the work of Levent Alpöge with Claude. It excludes the upstream main theorem and its final nonvanishing criterion.

```lean
NexusZ.onLineMean (A : NexusZ.ArithmeticBound) : DirichletLZerosOnLine
NexusZ.dirichletMean : DirichletLZerosOnLine
```

The first theorem takes the bound as an argument. The second supplies its proof from the external development. The [full Lean check](https://github.com/fazval23/GRH/actions/runs/52640303971/job/162900173969) passed for the [proof revision](https://github.com/fazval23/GRH/tree/15ca7dfaf4e5aa81e2a67e5e4d52ef1480f9818c) cited in all three editions.

## What the energy argument proves

Suppose the original prime remainder has a candidate pole at $\rho$ with $\beta=\Re\rho>1/2$. Pick $1/2<a<\alpha<\beta$. The one-sided bound and the signs of the residues on the real axis yield finite weighted mass $M_\alpha$. Integrating the remainder once gives

$$
A(t)=\int_1^{e^t} R(x)\,dx,\qquad
\int_0^\infty |A(t)e^{-\rho t}|^2\,dt\le\frac{M_\alpha^2}{2(\beta-\alpha)}.
$$

The Laplace transform of the accumulated mean is the Mellin transform of the remainder divided by $s$. A nonzero residue at $\rho$ would survive division by $\rho$. The finite energy instead forces the radial residue to vanish. The [proof](docs/mean.md) gives the exact finite sum, the domain of integration and the continuation argument.

## Verification status

| Result | Scope |
|---|---|
| [Accumulated mean](NexusZ/Mean.lean) | Lean verifies the change of integration order, analytic continuation, finite energy and the radial contradiction from a meromorphic representation and weighted mass. |
| [Dirichlet specialization](NexusZ/MeanDirichlet.lean) | The checked conditional theorem takes `ArithmeticBound` as its explicit argument. The [dependency check](Audit/Energy.lean) requires the twist selection, signed mass estimate and energy proof. It rejects the local-residue shortcut of version I. |
| [Finite formula](NexusZ/MeanSum.lean) and [energy constant](NexusZ/Constant.lean) | Lean verifies the exact contribution of each prime power and the bound above for every strict gap. |
| [Compact window](NexusZ/Discrete.lean) | Lean verifies the discrete Green identity and the variation bound for the centering error. The [projected obstruction](NexusZ/WindowMellin.lean) assumes a window-specific transform identity and explicit bounds. The mean proof is independent of this window assumption. |
| [Arithmetic adapter](Audit/EnergyFull.lean) | The [full audit](paper/v2/lean-ci-excerpt.txt) reported `PASS NexusZ.dirichletMean` for revision `15ca7df`. It traversed 49,831 project declarations, required `New.eventually_primeRemainder_le_rpow` and `New.star_inequality`, and reported only the three standard axioms listed below. |

The conditional check traced 240 project declarations for `NexusZ.onLineMean`. Only `propext`, `Classical.choice` and `Quot.sound` were found. The [negative controls](Audit/II/negative-controls.txt) exercise the exclusions on isolated fixtures. The project makes no claim of an independent arithmetic proof.

## Paper and source counts

The [18-page paper](paper/NEXUS-Z.pdf) links 15 numbered results to 33 Lean declarations. Appendix B lists eight additional upstream declarations behind the arithmetic input. The [mean-only build](paper/README.md#run-the-smaller-proof-independently) checks the conditional implication in 3,376 generated lines, down from 4,623 for the two compact files. The full project retains the window proof and quantitative refinements.

The [source inventory](paper/inventory.json) distinguishes 1,651 lines of local Lean development and 195 lines of Lean auditing from 476,914 distinct auxiliary lines in the pinned readable edition, including 475,068 reachable from the arithmetic input. Counts include blanks and comments and exclude Mathlib. The external files include adaptations and cannot be attributed to an individual author by line count.

## Reproduce the checks

Run on Linux with Git, curl, Python 3 and elan. The toolchain is Lean 4.35.0. The build downloads the pinned source and Mathlib cache. Run these commands from the repository root.

```bash
bash scripts/test-audit.sh
bash scripts/test-mean-audit.sh
bash scripts/check.sh compact
```

The compact build checks both versions. The script assembles the Lean files with a shared import to reduce repeated loading of Mathlib. It verifies the generated sources against [the original hash](Audit/compact.sha256) and [the energy hash](Audit/energy-compact.sha256). The [Lean log](Audit/II/lean-energy.txt) records the assumptions, the required declarations and the axiom audit.

For the larger arithmetic build, run `bash scripts/check.sh full`. It compiles the upstream auxiliary modules, tests the original adapter and then tests [the accumulated-mean adapter](Audit/EnergyFull.lean). The [upstream build guide](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh#build) recommends 24 GB of memory. The legacy command `bash scripts/check.sh conditional` checks version I in separate modules.

The finite audits use Python 3.12 and Wolfram Language. The [audit guide](Audit/II/README.md) includes the commands, the controls and the interpretation of the conjugate-pole model. The [first Python](Audit/python/) and [first Wolfram](Audit/wolfram/) audits are also preserved.

## Earlier work and attribution

[NEXUS-Z I](docs/transfer.md) introduced the one-sided transfer and the compact window. Its [conditional certificate](Audit/lean-compact.txt) uses local residues. Version II has a separate dependency path through the energy of the accumulated mean.

The [author and source list](SOURCES.md) distinguishes the NEXUS-Z contribution from the arithmetic source, the [inherited bibliography](docs/upstream-references.md) and the [Mathlib file credits](docs/mathlib-authors.md). The source archive is pinned to `lsernau/grh-lean` revision `72fead102f663d5c7a407964a13dc0cf9d977207`. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [ATTRIBUTION.md](ATTRIBUTION.md).
