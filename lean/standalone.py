"""Combine the proof into a fresh source file with only "import Std".

Run from the lean directory. The generated file is not an input of Lake.
The interface is copied verbatim before the construction.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
result = root / ".tmp" / "Standalone.lean"
result.parent.mkdir(exist_ok=True)
seen = {"Std"}
active = set()
chunks = ["import Std\n"]

def visit(module):
    if module in seen:
        return
    if module in active:
        raise ValueError(f"cyclic import {module}")
    active.add(module)
    path = root.joinpath(*module.split(".")).with_suffix(".lean")
    lines = []
    for line in path.read_text().splitlines():
        imp = re.fullmatch(r"import ([A-Za-z0-9_.]+)", line)
        if imp:
            visit(imp.group(1))
        else:
            lines.append(line)
    chunks.append(f"\n/- From {path.relative_to(root)} -/\n")
    chunks.append("\n".join(lines).strip()+"\n")
    active.remove(module)
    seen.add(module)

visit("Main")
sources = {root/(module.replace(".", "/")+".lean") for module in seen - {"Std"}}
expected = set(root.glob("*.lean")) | set((root/"Cylinder").rglob("*.lean"))
if sources != expected:
    raise ValueError(f"unexpected sources {sources ^ expected}")
result.write_text("".join(chunks))
print(f"Combined all {len(sources)} project sources. Sole import is Std.")
