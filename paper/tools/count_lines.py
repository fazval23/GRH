"""Run after scripts/prepare.py and scripts/compact.py. No Lean compilation needed."""
from hashlib import sha256
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[2]
build = root / ".build/grh"
audit = root / "Audit"
pin = (audit / "sources.txt").read_text().splitlines()[0].split()[-1]
locked = {name: digest for digest, name in
          (row.split() for row in (audit / "sources.sha256").read_text().splitlines())}

def read(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected source digest for {path}")
    return data.decode()

def size(files):
    return dict(files=len(files), lines=sum(len(f.splitlines()) for f in files))

def local(*patterns):
    return size([p.read_text() for pattern in patterns for p in root.glob(pattern)])

# Mirror the import scanner of prepare.py. One key per module, even if shared.
src = {n: read(build / "src" / (n.replace(".", "/") + ".lean"), h) for n, h in locked.items()}
src.update({"NexusZ." + p.stem: p.read_text() for p in (root / "NexusZ").glob("*.lean")})
def closure(*roots):
    seen, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n in seen or n.startswith(("Mathlib", "Lean")):
            continue
        seen.add(n)
        for line in src[n].splitlines():
            if line.startswith("import "):
                todo.extend(line.split("--")[0].split()[1:])
    return seen & locked.keys()

def modules(names):
    return size([src[n] for n in names])

c = closure("NexusZ.Conditional", "NexusZ.WindowBound")
a = closure("NexusZ.Input")
if (c | a) != locked.keys() or (c | a) != closure("NexusZ.Full", "NexusZ.WindowBound"):
    raise ValueError("Full external closure disagrees with the source manifest")

# Count generated bodies verbatim, including blanked imports and inserted scope endings.
compact = read(build / "Compact.lean", (audit / "compact.sha256").read_text().split()[0])
parts = re.split(r"^-- ([\w.]+)\nsection\n", compact, flags=re.M)
excerpts = {}
for n, body in zip(parts[1::2], parts[2::2]):
    if n not in locked:
        continue
    if not body.endswith("\nend\n") or n in excerpts:
        raise ValueError(f"Unexpected block boundary for {n}")
    excerpts[n] = len(body.removesuffix("\nend\n").splitlines())
if not excerpts or not excerpts.keys() <= c:
    raise ValueError("Unexpected external blocks in Compact.lean")

report = {
    "unit": "Physical lines including comments and blanks, excluding Mathlib and toolchains.",
    "local_scope": "Current NEXUS-Z source and adaptations. Excludes generated copies and paper tools.",
    "local": {
        "proofs": local("NexusZ/*.lean"),
        "lean_audits": local("Audit/*.lean"),
        "python_audits": local("Audit/**/*.py"),
        "wolfram_audits": local("Audit/**/*.wl"),
        "build_scripts": local("scripts/*.py", "scripts/*.sh"),
    },
    "source": f"lsernau/grh-lean@{pin}/grh",
    "external_scope": "Module reachability, not declarations used. Includes the edited NexusZ.Input.",
    "external": {
        "conditional": modules(c), "arithmetic": modules(a), "shared": modules(c & a),
        "conditional_only": modules(c - a), "arithmetic_only": modules(a - c),
        "union": modules(c | a), "edited_input_in_union": modules({"NexusZ.Input"}),
    },
    "compact_scope": "External bodies only. Includes blanked imports and generated scope endings. Excludes wrappers. Alternative to modular conditional input, never added to the union.",
    "compact_external": dict(blocks=len(excerpts), lines=sum(excerpts.values()), by_module=excerpts),
}
(root / "paper/inventory.json").write_text(json.dumps(report, indent=2) + "\n")
