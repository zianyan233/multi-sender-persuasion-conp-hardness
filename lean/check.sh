#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
./locked bash -ec '
  lean --version
  lake build
  lake env lean -DwarningAsError=true Audit.lean
' 2>&1 | tee "$tmp"
python3 -I - "$tmp" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
actual = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log))
if not expected or set(expected) != set(actual):
    raise SystemExit("Incomplete axiom report")
for name, names in actual.items():
    extras = set(map(str.strip, names.split(","))) - {"propext", "Classical.choice", "Quot.sound"}
    if extras:
        raise SystemExit(f"Unexpected dependencies for {name} {extras}")
for src in Path(".").glob("*.lean"):
    if re.search(r"\b(axiom|sorry|admit|sorryAx|native_decide)\b", src.read_text()):
        raise SystemExit(f"Unexpected placeholder or additional assumption in {src}")
if re.search(r"\b(error|sorry)\b", log, re.I):
    raise SystemExit("Check build output")
line = f"Audit passed for {len(expected)} declarations. Standard axioms only."
print(line)
Path("build.log").write_text(log + line + "\n")
PY
