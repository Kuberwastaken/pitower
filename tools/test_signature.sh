#!/usr/bin/env bash
# A signature test only. The downloaded theorem body is deliberately discarded.
set -euo pipefail
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
tmp=$(mktemp -d)
curl -fsSL "https://raw.githubusercontent.com/openai/math/$rev/lean/OAI/NumberTheory/Transcendence/Schanuel.lean" > "$tmp/upstream"
{
  echo 'import PiTower'
  echo 'namespace OAI.NumberTheory.Transcendence'
  sed -n '/^theorem schanuel /,/ :=$/p' "$tmp/upstream" | sed 's/^theorem /axiom /;s/ :=$//'
  echo 'end OAI.NumberTheory.Transcendence'
  sed '/^import /d' PiTowerUnconditional.lean
} > "$tmp/SignatureTest.lean"
lake env lean "$tmp/SignatureTest.lean" | tee "$tmp/log"
# Every wrapper must actually depend on the external statement.
test "$(grep -o 'OAI.NumberTheory.Transcendence.schanuel' "$tmp/log" | wc -l)" -eq "$(grep -c '^#print axioms' PiTowerUnconditional.lean)"
