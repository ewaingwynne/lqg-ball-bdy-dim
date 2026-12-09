#!/usr/bin/env bash
# Project gate. Run from anywhere; exits non-zero on the first failing check.
#   tools/check.sh          full gate (build + all checkers)
#   tools/check.sh --quick  checkers only, no lake build
#   CHECK_TRACKED=1 tools/check.sh  build only git-tracked modules (use while workers have untracked files)
# Non-module project (AUTO-1): the base library is not written in the Lean module system.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
FILTER='could not canonicalize path\|getpwuid_r'

if [[ "${1:-}" != "--quick" ]]; then
  if [[ "${CHECK_TRACKED:-0}" == "1" ]]; then
    echo "== lake build (tracked modules only)"
    lake build $(git ls-files 'LQGBallBdyDim/*.lean' | sed 's/\.lean$//; s#/#.#g') 2>&1 | grep -v "$FILTER" | tail -n 20
  else
    echo "== lake build"
    lake build 2>&1 | grep -v "$FILTER" | tail -n 20
  fi
  test "${PIPESTATUS[0]}" -eq 0
  echo "== joint import (no duplicate declarations across modules)"
  mkdir -p .lake/probes/gate
  git ls-files 'LQGBallBdyDim/*.lean' | sed 's/\.lean$//; s#/#.#g; s/^/import /' > .lake/probes/gate/AllImports.lean
  out="$(lake env lean .lake/probes/gate/AllImports.lean 2>&1 | grep -v "$FILTER" || true)"
  rm -f .lake/probes/gate/AllImports.lean
  if [[ -n "$out" ]]; then echo "$out" | head -n 20; echo "joint import failed"; exit 1; fi
fi

echo "== file size (<= 1500 lines) and no symlinks"
bad=0
while IFS= read -r f; do
  if [[ -L "$f" ]]; then echo "symlink: $f"; bad=1; fi
  n=$(wc -l < "$f"); if (( n > 1500 )); then echo "too long ($n): $f"; bad=1; fi
done < <(find LQGBallBdyDim -name '*.lean' 2>/dev/null)
(( bad == 0 ))

if [[ -f frozen-anchor-manifest.json ]]; then
  echo "== frozen anchors"
  python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json --allow-non-module
  if [[ "${1:-}" != "--quick" ]]; then
    echo "== elaborated ABI hashes"
    python3 -I tools/leanprobe.py verify-abi frozen-anchor-manifest.json
    echo "== external-dependency closure (UNSOUND fails)"
    python3 -I tools/leanprobe.py externals-all frozen-anchor-manifest.json
  fi
else
  echo "== frozen anchors: no manifest yet; checking for stray placeholders"
  if grep -rnwE 'sorry|admit' --include='*.lean' LQGBallBdyDim; then
    echo "unauthorized placeholder (no manifest exists)"; exit 1
  fi
fi

echo "== forbidden constructs"
pattern='set_option[[:space:]]+(maxHeartbeats|synthInstance\.maxHeartbeats|maxRecDepth|debug\.)|native_decide|implemented_by|@\[extern|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]|decide[[:space:]]*:=[[:space:]]*true|Lean\.ofReduceBool|trustCompiler'
if grep -rnE "$pattern" --include='*.lean' LQGBallBdyDim; then
  echo "forbidden construct found"; exit 1
fi
echo "ALL CHECKS PASSED"
