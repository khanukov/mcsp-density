#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 tests/source.py
python3 tests/orbit.py
python3 tests/gap.py
