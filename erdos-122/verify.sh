#!/usr/bin/env bash
# Run in the patched checkout. Requires the Lean toolchain in lean-toolchain.
set -euo pipefail

bundle_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
pin=4626aa830337c431b4440326bb6a557b83aa6b46
actual=$(git rev-parse HEAD)
if [[ "$actual" != "$pin" ]]; then
  echo "Expected checkout $pin, found $actual" >&2
  exit 1
fi
git diff --exit-code "$pin" -- lean-toolchain lake-manifest.json
echo "Formal Conjectures $actual"
lake env lean --version
lake --wfail build 'FormalConjectures.ErdosProblems.«122»'
lake --wfail build +Verify6654
lake env leanchecker -v Erdos122Proof
lake env lean --run "$bundle_dir/Replay6654.lean"
echo 'The target, explicit type check, axiom audit, and three module replays passed.'
