#!/usr/bin/env bash
# Use a large Linux host with elan, git, Python 3 and ample disk for openai/math.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "${1:-$here/oai-build}"
work=$(cd "${1:-$here/oai-build}" && pwd)
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
if [[ ! -d "$work/math/.git" ]]; then
  git init "$work/math"
  git -C "$work/math" remote add origin https://github.com/openai/math.git
  git -C "$work/math" sparse-checkout set lean
fi
cd "$work/math"
if [[ $(git rev-parse --verify HEAD 2>/dev/null || true) != "$rev" ]]; then
  git fetch --depth=1 --filter=blob:none origin "$rev"
  git checkout --detach "$rev"
fi
git diff --quiet HEAD -- lean || { echo "Modified upstream files" >&2; exit 1; }
cd lean
lake exe cache get
lake build OAI.NumberTheory.Transcendence.Schanuel
check=$(mktemp -d "$work/check.XXXXXXXX")
cp "$here"/PiTower{,Unconditional}.lean "$check/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -o PiTower.olean PiTower.lean
  lean PiTowerUnconditional.lean > result.txt
' bash "$check"
cat "$check/result.txt"
python3 "$here/tools/check_axioms.py" "$check/PiTowerUnconditional.lean" "$check/result.txt"
echo "Audit log in $check/result.txt"
