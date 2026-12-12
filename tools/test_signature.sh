#!/usr/bin/env bash
# Only a signature test. The temporary module has no upstream proof body.
set -euo pipefail
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
tmp=$(mktemp -d)
module=OAI/NumberTheory/Transcendence/Schanuel
mkdir -p "$tmp/$(dirname "$module")"
curl -fsSL "https://raw.githubusercontent.com/openai/math/$rev/lean/$module.lean" > "$tmp/upstream"
{
  echo 'import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis'
  echo 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic'
  echo 'import Mathlib.Analysis.SpecialFunctions.Pow.Real'
  echo 'namespace OAI.NumberTheory.Transcendence'
  sed -n '/^theorem schanuel /,/ :=$/p' "$tmp/upstream" | sed 's/^theorem /axiom /;s/ :=$//'
  echo 'end OAI.NumberTheory.Transcendence'
} > "$tmp/$module.lean"
cp PiTower{,Unconditional}.lean "$tmp/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -o "$2.olean" "$2.lean"
  lean -o PiTower.olean PiTower.lean
  lean PiTowerUnconditional.lean > result.txt
' bash "$tmp" "$module"
cat "$tmp/result.txt"
# All six wrappers must actually use the extracted statement.
test "$(grep -o 'OAI.NumberTheory.Transcendence.schanuel' "$tmp/result.txt" | wc -l)" -eq "$(grep -c '^#print axioms' PiTowerUnconditional.lean)"
