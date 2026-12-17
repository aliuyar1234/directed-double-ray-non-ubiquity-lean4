#!/bin/sh
# Rebuild and replay the proof using only the pinned Lean distribution.
set -eu
cd "$(dirname "$0")/lean"
unset PYTHONOPTIMIZE || true
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .tmp
export TMPDIR="$PWD/.tmp"
unset LEAN_PATH LEAN_SRC_PATH || true
lean --version
lake --version
echo 'Checking project sources, options and dependencies'
python3 - <<'PY'
import json,re
from pathlib import Path
src=sorted(Path('.').glob('*.lean'))+sorted(Path('Cylinder').rglob('*.lean'))
assert src and not json.loads(Path('lake-manifest.json').read_text())['packages']
options=Path('lakefile.toml').read_text()
assert 'warningAsError = true' in options and 'autoImplicit = false' in options
bad=re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|lcProof|trustCompiler|set_option|opaque|extern)\b|@\[extern')
for file in src:
    s=file.read_text()
    m=bad.search(s)
    if m: raise SystemExit(f'{file}: {m.group()}')
assert not re.search(r'^\s*import\s+',Path('Interface.lean').read_text(),re.M)
print(len(src),'Lean sources checked')
PY
echo 'Cleaning Lake build outputs'
lake clean
echo 'Checking the interface in isolation'
lean -DautoImplicit=false -DwarningAsError=true -o .tmp/Interface.olean Interface.lean
rm -f .tmp/Interface.olean .tmp/Interface.olean.private .tmp/Interface.olean.server .tmp/Interface.ir
echo 'Checking combined source before creating any project build products'
python3 standalone.py
lean -DautoImplicit=false -DwarningAsError=true .tmp/Standalone.lean > .tmp/flat-axioms.txt
cat .tmp/flat-axioms.txt
echo 'Building all targets'
lake build
echo 'Checking theorem axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true Main.lean > .tmp/axioms.txt
cat .tmp/axioms.txt
python3 - <<'PY'
from pathlib import Path
lines=Path('.tmp/axioms.txt').read_text().splitlines()
if lines != Path('.tmp/flat-axioms.txt').read_text().splitlines():
    raise SystemExit('Axiom results differ between the two builds')
for name in ['directedDoubleRayCounterexample','notUbiquitous','oneEndedObstruction']:
    entry=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert entry in lines,entry
PY
for module in Interface Cylinder Main; do
    echo "Replaying $module with leanchecker"
    lake env leanchecker "$module"
done
if [ "${1:-}" = --fresh ]; then
    echo 'Replaying Main with leanchecker --fresh'
    lake env leanchecker --fresh Main
fi
rm -f .tmp/Standalone.lean .tmp/flat-axioms.txt .tmp/axioms.txt
echo 'All requested Lean checks passed.'
