#!/usr/bin/env bash
# Axiom audit for one Lean project: scripts/audit.sh <project>/lean
# Fails if a source file contains a proof shortcut, or if any theorem listed in
# Audit.lean depends on anything beyond propext, Classical.choice and Quot.sound.
set -euo pipefail
cd "$1"

if grep -rnE '\b(sorry|admit|native_decide|sorryAx|unsafe|extern|axiom)\b' --include='*.lean' .  --exclude-dir=.lake; then
  echo "FAIL: proof shortcut or new axiom in the sources above" >&2
  exit 1
fi

out=$(lake env lean -DwarningAsError=true Audit.lean 2>&1) || { echo "$out" >&2; exit 1; }
echo "$out"

expected=$(grep -c '^#print axioms ' Audit.lean)
allowed='depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)*\]$'
clean=$(grep -cE "$allowed" <<<"$out" || true)
if grep 'axioms' <<<"$out" | grep -vE "$allowed"; then
  echo "FAIL: unexpected axiom above" >&2
  exit 1
fi
if [ "$clean" != "$expected" ]; then
  echo "FAIL: $clean of $expected audited theorems reported standard axioms only" >&2
  exit 1
fi
echo "PASS: all $expected audited theorems use only propext, Classical.choice, Quot.sound."
