#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
lake env bash -s -- "$build" <<'BUILD' | tee "$build/axioms.log"
set -euo pipefail
export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -DwarningAsError=true -o "$1/Persuasion.olean" Persuasion.lean
lean -j1 -DwarningAsError=true Probe.lean
BUILD
python3 -I -B - "$build/axioms.log" <<'PY'
import re
import sys
from pathlib import Path
log = Path(sys.argv[1]).read_text()
expected = re.findall(r"^#print axioms (\S+)$", Path("Probe.lean").read_text(), re.M)
reports = re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]$", log, re.M)
if len(set(expected)) != 16 or [name for name, _ in reports] != expected:
    raise SystemExit("Incomplete axiom report")
for name, axioms in reports:
    used = {a.strip() for a in axioms.split(",") if a.strip()}
    if used - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies for {name}: {used}")
print(f"PASS: {len(expected)} declarations use only standard axioms")
PY
