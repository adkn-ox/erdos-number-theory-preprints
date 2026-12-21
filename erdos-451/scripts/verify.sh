#!/usr/bin/env bash
# Execute from any directory after installing the Lean toolchain and Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if command -v sha256sum >/dev/null; then
  sha256sum -c --quiet scripts/openai-sha256.txt
else
  shasum -a 256 -c scripts/openai-sha256.txt > /dev/null
fi
echo "OpenAI source inventory verified."
lake env lean --version
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Verify.lean | tee "$log"
# Restrict every reported axiom list to the standard Lean foundations.
python3 - "$log" <<'PY'
from pathlib import Path
import re,sys
report=Path(sys.argv[1]).read_text()
lists=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
names=set(re.findall(r"^#print axioms (\S+)",Path("Verify.lean").read_text(),re.M))
if {k for k,_ in lists} != names: raise SystemExit("Axiom report incomplete")
for name,body in lists:
    extra=set(a.strip() for a in body.split(","))-{"propext","Classical.choice","Quot.sound"}
    if extra: raise SystemExit(f"Unexpected axiom in {name}: {extra}")
print(f"Verified the axiom lists of {len(names)} declarations.")
PY
