# NEXUS-Z · Paper and verification

**Fernando Zavala Zuloaga and ChatGPT**

## Technical review draft · 31 December 2026

[NEXUS-Z-Technical.pdf](technical/NEXUS-Z-Technical.pdf) · [Source and reproduction guide](technical/README.md) · [LaTeX](technical/main.tex) · [New numerical tests](technical/check_kernel.py)

The first page states the question for review. The second page offers three reading routes. The draft traces the comparison of determinants and the simultaneous twist selection to their Lean sources, gives a sharp bound for the accumulated energy and works out the projected Mellin identity for one concrete window. The sharp estimate, the criterion using the positive part and the concrete projection are paper proofs. The existing Lean results are unchanged.

## Reader’s edition · 30 December 2026

[NEXUS-Z-v2.pdf](v2/NEXUS-Z-v2.pdf) · [LaTeX source](v2/main.tex) · [Worked examples in Python](v2/check_examples.py) · [Selected Lean log lines](v2/lean-ci-excerpt.txt)

The first two pages explain why a hypothetical zero and a one-sided estimate make incompatible predictions for a single average. Pages 3–9 follow a prime, a double zero and two simple signals. Try the questions on page 10 before looking at the answers. Pages 11–12 explain what the formal statements say and link the steps to the technical paper and Lean.

Run `make -C paper/v2` from the repository root with Python 3.8+ and Tectonic. To check just the examples, run `make -C paper/v2 check`. The examples use only the Python standard library. The original Python and Wolfram audits are listed below. The reader’s edition adds no new Lean assumptions or theorems.

## Technical edition · 29 December 2026

[NEXUS-Z.pdf](NEXUS-Z.pdf) · [LaTeX source](main.tex) · [Bibliography](references.bib) · [Full attribution](../SOURCES.md)

The 18-page paper proves a conditional implication for Dirichlet L-functions. The checked theorem `NexusZ.onLineMean` takes `NexusZ.ArithmeticBound` as an explicit argument. The geometric construction of that argument belongs to the separate full build. The conditional proof uses neither the upstream main theorem nor its final nonvanishing criterion.

## Reading the evidence

| Question | Where to look |
|---|---|
| What is formally checked? | [Full types printed by Lean](lean-statements.txt) and the [compact audit](../Audit/II/lean-energy.txt). Appendix A on page 17 maps 15 numbered results to 33 declarations with pinned links. |
| Where does the arithmetic estimate come from? | Section 2.4 and Appendix B on page 18. The [adapter](../Audit/EnergyFull.lean) supplies the proof. The [full job](https://github.com/fazval23/GRH/actions/runs/52640303971/job/162900173969) reported `PASS NexusZ.dirichletMean` for revision `15ca7df`. The [log excerpt](v2/lean-ci-excerpt.txt) preserves the dependencies and axioms. |
| What can be omitted? | [Reduced build and axiom log](mean-only.txt). The mean proof includes the radial energy argument. The exact energy constant, finite-sum formula, earlier proof and window branch are available in the compact build. |
| What did the numerical checks establish? | [Python and Wolfram audit guide](../Audit/II/README.md), [earlier window experiments](../Audit/wolfram/README.md), [fresh Wolfram results and hashes](wolfram-replay.txt). Section 7 distinguishes actual finite prime sums from artificial pole models. |

## Build the technical paper

From the repository root, run `make -C paper` with Tectonic, including its BibTeX support. All LaTeX files, vector figures and the generated table are tracked. This step requires no Lean installation. Links in the PDF target the [audited project snapshot](https://github.com/fazval23/GRH/tree/15ca7dfaf4e5aa81e2a67e5e4d52ef1480f9818c) and the [pinned readable edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).

## Size and provenance

The [inventory](inventory.json) counts physical lines, including blanks and comments. File counts measure source reachability. They do not measure the size of a proof term or personal authorship.

| Scope | Files | Lines |
|---|---:|---:|
| Local Lean development, including adaptations | 18 | 1,651 |
| Local Lean audits and adapters | 7 | 195 |
| Python and Wolfram tests | 10 | 656 |
| Build and preparation scripts | 7 | 257 |
| **Local total before the paper, excluding CI** | **42** | **2,759** |
| Readable edition, modular conditional support | 17 | 6,829 |
| Readable edition, arithmetic input with imports | 795 | 475,068 |
| Overlap of the preceding two rows | 12 | 4,983 |
| **Distinct external auxiliary sources** | **800** | **476,914** |

The external count includes the 237-line edited input. The arithmetic import adds 470,085 lines beyond the modular conditional set. The readable edition credits Levent Alpöge with Claude for the argument and Claude for that edition's Lean text. The project keeps [upstream attribution](../ATTRIBUTION.md), the [author index](../docs/mathlib-authors.md) and [source checksums](../Audit/sources.sha256). Mathlib itself, toolchains and generated duplicates are excluded.

The compact analytic support uses 2,673 lines across 11 excerpts, excluding section wrappers. The mean-only target reduces the entire generated compact check from 4,623 to 3,376 lines, saving 1,247 lines (26.97%). These counts describe alternative builds. Neither is added to the source inventory. The arithmetic construction is unchanged.

## Run the smaller proof independently

The commands below prepare the two authenticated input files without compiling the larger targets. Use the Linux prerequisites listed in the [project README](../README.md).

```bash
python3 scripts/prepare.py
python3 scripts/compact.py
python3 scripts/energy.py compact
python3 paper/tools/mean_only.py
cd .build/grh
lake exe cache get
lake env lean --tstack=400000 -o MeanOnly.olean MeanOnly.lean
LEAN_PATH="$PWD" lake env leanchecker --verbose MeanOnly
```

The generator checks both SHA-256 manifests and writes only to the ignored build directory. The reduced file imports Mathlib directly. Both the standard and reduced audits find 240 project declarations for the conditional theorem. The replay checks the module over its imports.

## Reproduce the table and checks

Run from the repository root. Use the compact mode to include the additional window and quantitative results. The concordance generator checks that every numbered result has an entry and that each declaration occurs in the cited source. Lean then checks the names against the compiled modules. The [generated rows](sections/rows.tex) are tied to the pinned snapshot.

```bash
bash scripts/check.sh compact
python3 paper/tools/count_lines.py
python3 paper/tools/concordance.py
(cd .build/grh && LEAN_PATH="$PWD" lake env lean PaperNames.lean)
bash scripts/test-audit.sh
bash scripts/test-mean-audit.sh
```

Run `bash scripts/check.sh full` separately to test the complete arithmetic adapter. This changes the generated energy file. Run the compact assembly again before building the smaller proof.

For the three Python checks use Python 3.12.16 and [the pinned packages](../Audit/python/requirements.txt). Versions appear in the JSON reports. All three comparisons passed byte for byte in the recorded environment.

```bash
set -eo pipefail
python3 -m pip install -r Audit/python/requirements.txt
python3 Audit/python/verify.py | cmp - Audit/python/results.json
python3 Audit/II/verify.py | cmp - Audit/II/results.json
python3 Audit/II/mean.py | cmp - Audit/II/mean.json
```

For Wolfram Language, evaluate each file separately. Front ends may use different numeric display formats. Compare the predicates and tolerances in the corresponding output files.

```bash
for file in Audit/wolfram/*.wl Audit/II/*.wl; do
    wolframscript -code "Print[Get[\"$file\"]]"
done
```
