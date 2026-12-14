#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' MCSP/*.lean MCSP/Direct/*.lean | sort -u)
test "${#modules[@]}" -gt 0
lake env lean --run scripts/KernelReplay.lean "${modules[@]}"
