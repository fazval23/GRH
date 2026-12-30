"""Build the conditional mean proof directly over Mathlib, using audited inputs."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[2]
build = root / ".build/grh"


def checked(manifest):
    digest, name = (root / "Audit" / manifest).read_text().split()
    data = (root / name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Check {name} against Audit/{manifest} before proceeding.")
    return data.decode()


def cut(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


compact = checked("compact.sha256")
energy = checked("energy-compact.sha256")
header = compact[:compact.index("-- NexusZ.LandauL1\nsection")]
imports = cut(compact, "-- New.Reduction.Zeros.PrimeError\nsection", "-- NexusZ.TwistL1\nsection")
mass = cut(compact, "noncomputable def weightedMass ", "\n\n")
bound = cut(compact, "def ArithmeticBound : Prop", "\n\n")
defs = f"""section
open Set MeasureTheory Filter
namespace New
{mass}
end New
end

section
open Complex DirichletCharacter Filter Real New
namespace NexusZ
{bound}
end NexusZ
end
"""
proof = cut(energy, "-- NexusZ/Primitive.lean\nsection", "-- NexusZ/Mellin.lean\nsection")
audit = cut(energy, "-- Audit/Energy.lean\nsection", "  NexusAudit.check `NexusZ.discrete_green") + "end\n"
parts = [header + imports, defs, proof, audit]
text = "".join(parts)
out = build / "MeanOnly.lean"
out.write_bytes(text.encode())
print(f"{out.name}  {sha256(out.read_bytes()).hexdigest()}")
for key, value in zip(["support and header", "definitions", "proof modules", "audit", "total"],
                      parts + [text]):
    print(f"{key:20s} {len(value.splitlines()):5d}")
