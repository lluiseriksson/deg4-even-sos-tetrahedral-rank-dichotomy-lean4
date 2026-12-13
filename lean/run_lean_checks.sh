#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
lake build --wfail

echo "=== Running Axiom Audit ==="
OUT=$(lake env lean Audit.lean 2>&1)
echo "$OUT"

if echo "$OUT" | grep -Eq "sorryAx|ofReduceBool|trustCompiler|error:"; then
  echo "AXIOM AUDIT FAILED!"
  exit 1
fi

echo "=== Checking zero sorry in Envelope7/ ==="
if grep -rn "sorry" Envelope7/ Envelope7.lean; then
  echo "FOUND sorry!"
  exit 1
fi

echo "ALL LEAN CHECKS AND AXIOM AUDIT PASSED!"
