# Sources and contributions

## NEXUS-Z

**Fernando Zavala Zuloaga and ChatGPT (OpenAI)** developed the NEXUS-Z presentation of the DUG detector and its energy arguments. Fernando set the research direction and the constraint on permissible auxiliary results. ChatGPT assisted with the mathematical derivations, Lean code, computational tests and exposition. These credits concern the work in this repository. The attribution of the underlying arithmetic is given separately below.

* [NEXUS-Z I](docs/transfer.md) develops the passage from a one-sided estimate to absolute integrability, the discrete centering correction and a window energy argument. Its Lean proof of the conditional conclusion uses a local residue argument.
* [NEXUS-Z II](docs/mean.md) develops the discrete window identity, a projected Mellin argument and the energy of an accumulated mean in logarithmic coordinates. The two detectors have distinct hypotheses. The [Lean sources](NexusZ/) give their exact statements.

## Arithmetic and Lean sources

The pinned source is the **readable edition** of [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/README.md), revision `72fead102f663d5c7a407964a13dc0cf9d977207`, directory `grh`. Its README credits **Levent Alpöge with Claude** for the proof and **Claude (Anthropic)** for the Lean text and documentation of that edition. Its [notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE) identifies **Anthropic, PBC** as the 2026 copyright holder. The upstream README links to [Alpöge’s remarks](https://alpo.ge/remark.pdf). These are the upstream project's credits. The repository name identifies the distribution.

| Pinned file | Use in NEXUS-Z |
|---|---|
| [OneSidedBound.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean) | The auxiliary estimate `New.eventually_primeRemainder_le_rpow`. The conditional formulation states its required content as `NexusZ.ArithmeticBound`. The full build extracts the arithmetic part before `New.grh`. |
| [QuadraticTwist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean) | Selection of one prime twist for all characters at the enlarged level in the required region. |
| [EntireLFunction.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/EntireLFunction.lean) and [PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean) | The regularized L-functions, prime-power weights, normalization of the remainder and residue formula. |
| [Landau.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean) | The polar representation and local abscissa lemmas. [LandauL1.lean](NexusZ/LandauL1.lean) adapts the positive-density argument. [RealAbscissa.lean](NexusZ/RealAbscissa.lean) isolates its mass estimate in II. |
| [Criterion.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean) | Source of adapted twist-selection and multiplicity calculations in [TwistL1.lean](NexusZ/TwistL1.lean) and [PolarEnergy.lean](NexusZ/PolarEnergy.lean). The original criterion module is excluded from the build. [MeanDirichlet.lean](NexusZ/MeanDirichlet.lean) adapts the selection, counting and reflection arguments to use the accumulated mean. |
| [Statements.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean), [ZeroSymmetry.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/ZeroSymmetry.lean) and [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Main.lean) | Statement types, change of level and reflection. [Conditional.lean](NexusZ/Conditional.lean) adapts the reduction to the original level and the symmetry argument. Neither upstream main module is imported. |

[Source preparation](scripts/prepare.py), [source hashes](Audit/sources.sha256) and the [Lean dependency auditor](Audit/Check.lean) distinguish adapted code from the declarations used in a proof. Consult the [project README](README.md) for build status. This bibliography makes no claim that every upstream module was compiled locally.

## Mathematical background

The [complete bibliography supplied with the pinned edition](docs/upstream-references.md) is included with its original scope notes. It retains 228 entries and the inventory of files outside that comparison. The following references explain the analytic steps. They are selected from the source files above and their bibliographies. The upstream [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md) and [inherited bibliography](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/REFERENCES.md) give further references, including sources for the geometry underlying the arithmetic inequality. The bibliography records which citations were checked and which were only located or left unchecked. The table below does not imply independent verification of every historical citation.

| Authors and works | Connection |
|---|---|
| E. Landau, *Über einen Satz von Tschebyschef* (1905). D. V. Widder, *The Laplace Transform* (1941), Chapter II, Theorem 5b. | Singularity at a finite real abscissa of convergence for a transform of one sign. |
| H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge University Press (2007), Chapters 9, 10 and 15. | Character sums, the functional equation, reflection of zeros and the Landau argument, especially Lemma 15.1. |
| H. Davenport, *Multiplicative Number Theory*. | Orthogonality and partial summation for the prime remainder, Dirichlet theta series and bounds for character sums. |
| G. Pólya and I. M. Vinogradov, independent character-sum estimates (1918). | The [Pólya–Vinogradov inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/PolyaVinogradov.lean) used in twist selection. |
| M. Jutila, *On mean values of Dirichlet polynomials with real characters*, Acta Arithmetica 27 (1975). D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arithmetica 72 (1995). | Mean-value methods cited in the upstream treatment of quadratic twists. |
| Masatoshi Suzuki, [*On variants of Chebyshev’s conjecture*](https://arxiv.org/abs/2411.07436) (2024). | Related work on signs of weighted prime sums, cited as background by the upstream criterion. |

The [upstream main inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean) also discusses earlier size and divisibility arguments by I. Pritsker, A. Granville and H. Stark, E. Bombieri and M. van Frankenhuijsen. Their role here is historical context. The arithmetic estimate comes from the pinned Alpöge development.

The analysis uses the von Mangoldt function and Dirichlet characters, Mellin and Laplace transforms, Fourier uniqueness, integration by parts, the Fubini and Tonelli theorems, and the Cauchy–Schwarz and Young inequalities. In particular, the written Mellin bound in NEXUS-Z I uses Cauchy–Schwarz. [Mellin.lean](NexusZ/Mellin.lean) and [LogEnergy.lean](NexusZ/LogEnergy.lean) use a scaled form of Young’s inequality to prove the vanishing limit.

## Lean and Mathlib contributors

The formalization uses [Lean 4.35.0](https://github.com/leanprover/lean4/tree/v4.35.0), Lake and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. We thank their maintainers and contributors. The [author index](docs/mathlib-authors.md) records the header credits for the 121 files named in the attribution map or cited directly here. The following sample of Mathlib files is directly relevant to the analytic arguments or is identified in the upstream attribution of adapted declarations. Names are those listed in each file's author header at the pinned revision.

| Mathlib module | Authors listed in the file |
|---|---|
| [`NumberTheory.LSeries.PrimesInAP`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/PrimesInAP.lean) | Michael Stoll |
| [`NumberTheory.LSeries.DirichletContinuation`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean) | David Loeffler, Michael Stoll |
| [`NumberTheory.LSeries.SumCoeff`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/SumCoeff.lean) | Xavier Roblot |
| [`Analysis.Calculus.LogDeriv`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/LogDeriv.lean) | Chris Birkbeck |
| [`Data.Int.CardIntervalMod`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Int/CardIntervalMod.lean) | Jeremy Tan |
| [`Analysis.SpecialFunctions.ImproperIntegrals`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean) | David Loeffler |
| [`MeasureTheory.Integral.IntegralEqImproper`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean) | Anatole Dedecker, Bhavik Mehta |
| [`MeasureTheory.Integral.Bochner.Basic`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) | Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne |
| [`MeasureTheory.Integral.Prod`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Prod.lean) | Floris van Doorn |
| [`Probability.Moments.ComplexMGF`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Moments/ComplexMGF.lean) | Rémy Degenne |

For the declaration-level mapping of the readable edition’s adaptations from Mathlib, see the preserved [ATTRIBUTION.md](ATTRIBUTION.md). The [upstream manifest](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/lake-manifest.json) pins Batteries, Aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient, Plausible and Cli. The [NOTICE](NOTICE) and [LICENSE](LICENSE) retain the upstream licensing information.

## Computational audits

[Python](https://www.python.org/) with [SymPy](https://www.sympy.org/), [mpmath](https://mpmath.org/) and [NumPy](https://numpy.org/) supports the symbolic, finite-sum and numerical checks. The [requirements file](Audit/python/requirements.txt) pins the package versions. [Wolfram Language](https://www.wolfram.com/language/) by Wolfram Research provides a separate symbolic and numerical evaluation. The [first Python audit](Audit/python/), [first Wolfram audit](Audit/wolfram/) and [second audit](Audit/II/) preserve scripts and outputs. They test identities, signs and normalizations at finite scales. They cannot establish the asymptotic arithmetic input.
