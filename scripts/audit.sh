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
                 "Direct.strongMCSP", "Direct.penalty_unbounded",
                 "Direct.fullTail", "Direct.fullRoundedTail", "Direct.fullMCSP",
                 "Direct.fullRoundedMCSP", "Direct.Orbit.evaluateBuild",
                 "Direct.FullTail.probability", "Direct.fullSource",
                 "Direct.Loaded.paste", "Direct.Loaded.assemble", "Direct.Loaded.tail",
                 "Direct.Loaded.roundedTail", "Direct.Loaded.probability", "Direct.Loaded.mcsp",
                 "Direct.Loaded.roundedMCSP", "Direct.Checker.sound", "Direct.Checker.complete",
                 "Direct.Checker.both", "Direct.Checker.exactCertificates", "Direct.Checker.roundTrip",
                 "Direct.Checker.Segment.stream", "Direct.Checker.forced",
                 "Direct.Checker.counterMachine", "Direct.Checker.counterBudget"):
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
# Also check the imports, since an explicit mathematical premise is invisible
# to a primitive axiom count. The public types are printed above.
pending = ["MCSP.Direct.Comparison"]
seen = set()
while pending:
    module = pending.pop()
    if module in seen:
        continue
    seen.add(module)
    src = pathlib.Path(*module.split(".")).with_suffix(".lean").read_text()
    pending.extend(re.findall(r"^import (MCSP[.][A-Za-z0-9_.]+)", src, re.M))
rank_modules = {"MCSP.Direct." + m for m in
                ("Rank", "Bridge", "Strong", "Interpolate", "Recursion")}
if seen & rank_modules or "MCSP.Direct.Full" not in seen:
    sys.exit(f"Unexpected import graph for the full proof: {sorted(seen)}")
print("Full proof import check passed. No rank modules imported.")
PY

bash scripts/replay.sh
