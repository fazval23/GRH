"""Reproduce the author index for adapted and directly cited Mathlib files."""
import re
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
base = Path(sys.argv[1]).resolve()
pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
paths = set(re.findall(r"`(Mathlib/[^`]+\.lean)`", (ROOT/"ATTRIBUTION.md").read_text()))
paths.update(re.findall(r"blob/"+pin+r"/(Mathlib/[^)]+\.lean)", (ROOT/"SOURCES.md").read_text()))
out = ["# Mathlib author index", "",
       "These entries cover every Mathlib source named in the [upstream declaration map](../ATTRIBUTION.md) "
       "or linked directly in [Sources](../SOURCES.md). They record file credits at revision "
       f"`{pin}`. A file can be present in the source distribution without occurring in the final proof. "
       "Transitive library dependencies are credited to their projects in the [notice](../NOTICE).",
       "", "Run `python scripts/credits.py path/to/mathlib` with the pinned checkout to regenerate this list.",
       "", "| Mathlib file | Author header |", "|---|---|"]
for path in sorted(paths):
    data = (base/path).read_text().split("-/", 1)[0]
    m = re.search(r"^Authors?:\s*(.*)", data, re.M | re.S)
    authors = " ".join(m.group(1).split()) if m else "No author header"
    authors = authors.replace("|", r"\|")
    url = f"https://github.com/leanprover-community/mathlib4/blob/{pin}/{path}"
    out.append(f"| [{path.removeprefix('Mathlib/')}]({url}) | {authors} |")
(ROOT/"docs/mathlib-authors.md").write_text("\n".join(out)+"\n")
print(len(paths), "Mathlib files indexed")
