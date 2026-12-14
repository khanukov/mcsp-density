#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by)\b' MCSP.lean MCSP/*.lean MCSP/Direct/*.lean; then
  echo 'Prohibited proof shortcut' >&2
  exit 1
fi
lake build
auditlog=$(mktemp)
trap 'rm -f "$auditlog"' EXIT
lake env lean Audit.lean | tee "$auditlog"
python3 - "$auditlog" <<'PY'
import pathlib, re, sys
out = pathlib.Path(sys.argv[1]).read_text()
want = re.findall(r"^#print axioms (\S+)", pathlib.Path("Audit.lean").read_text(), re.M)
for required in ("Direct.mcsp", "Direct.distributional", "Direct.recursiveTail",
                 "Direct.recursiveMCSP", "Direct.iteratedMCSP", "Direct.iteratedTail",
                 "Direct.strongMCSP", "Direct.penalty_unbounded"):
    if required not in want:
        sys.exit(f"Expected audit entry missing for {required}")
for name in want:
    pat = r"'" + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    match = re.search(pat, out)
    if not match:
        sys.exit(f"Unrecognized or absent audit output for {name}")
    unexpected = {a.strip() for a in (match[1] or "").split(",")} - {"", "propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        sys.exit(f"{name} has unexpected dependencies {unexpected}")
print(f"Audited {len(want)} named declarations")
PY
