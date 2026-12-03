#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--ci|--full-replay) ;;
  *) echo "Usage: ./verify.sh [--ci|--full-replay]" >&2; exit 2 ;;
esac
lean --version
# Fetch cache files for the actual mathlib imports with the project's pinned manifest.
modules=$(python3 - <<'PY'
from pathlib import Path
import re
mods = set()
for src in Path("ResetSpan").glob("*.lean"):
    mods.update(re.findall(r"^import (Mathlib\.[A-Za-z0-9_.]+)$", src.read_text(), re.M))
print(" ".join(sorted(mods)))
PY
)
lake exe cache get $modules
lake build ResetSpan Asymptotic
mkdir -p .lake/verification
lake env lean Audit.lean | tee .lake/verification/axioms.txt
python3 verification/check_axioms.py .lake/verification/axioms.txt
python3 verification/check_finite_layouts.py
if [[ "${1:-}" == --full-replay ]]; then
  for src in ResetSpan/*.lean ResetSpan.lean Asymptotic.lean; do
    module=${src%.lean}
    lake env leanchecker -j1 "${module//\//.}"
  done
elif [[ "${1:-}" != --ci ]]; then
  lake env leanchecker -j1 --fresh Asymptotic
fi
