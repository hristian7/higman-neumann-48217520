#!/usr/bin/env bash
# One-command check of the proof inside the Equational Theories Project (ETP).
#
#   bash check.sh              strict replay, kernel check and axiom audit (about 5-30 min the first time,
#                              mostly downloads)
#   bash check.sh --lean4lean  also run the independent Lean4Lean kernel (adds a few minutes)
#   bash check.sh --full       also build the whole ETP library with the patch (about 10 min on an
#                              8-core laptop with the Mathlib cache; much longer without it)
#
# Tested on Linux, including WSL2 on Windows; macOS is untested. Needs git, curl, python3, ripgrep (rg),
# sha256sum and elan
# (https://github.com/leanprover/elan). Everything is built under ./work, which is not tracked.
# The kernel replay (leanchecker) was killed with 12 GB of memory + 3 GB swap and passed with 12 GB + 24 GB swap.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
work="$here/work"
upstream=02b063b67143a897f070803482691c820770501d
lean4lean_commit=3dc52e0cd8a218e09de9ead031f52a2675734fe7
export PATH="$HOME/.elan/bin:$PATH"
want_lean4lean=false; want_full=false
for arg in "$@"; do
  case "$arg" in
    --lean4lean) want_lean4lean=true ;;
    --full) want_full=true ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done
for tool in git curl python3 rg sha256sum lake; do
  command -v "$tool" >/dev/null || { echo "missing tool: $tool" >&2; exit 1; }
done
mkdir -p "$work"

echo "== 1. ETP at the pinned commit, with the Lean patch"
etp="$work/etp"
if [ ! -d "$etp/.git" ]; then
  git init -q "$etp"
  git -C "$etp" remote add origin https://github.com/teorth/equational_theories.git
fi
git -C "$etp" fetch -q --depth=1 origin "$upstream"
git -C "$etp" checkout -q --detach FETCH_HEAD
git -C "$etp" reset -q --hard "$upstream"
git -C "$etp" clean -qfd -e .lake
git -C "$etp" apply "$here/patches/lean.diff"
git -C "$etp" apply --check "$here/patches/higman-data.diff" "$here/patches/higman-paper.diff"
echo "Patches apply cleanly to $upstream."
# The browsable copy in ./lean must match what the patch installs.
diff -r "$here/lean/HigmanNeumann48217520" "$etp/equational_theories/ManuallyProved/HigmanNeumann48217520"
diff "$here/lean/HigmanNeumann48217520.lean" "$etp/equational_theories/ManuallyProved/HigmanNeumann48217520.lean"
echo "The ./lean copy matches the patch."

echo "== 2. Mathlib cache, strict replay, kernel check and axiom audit"
cd "$etp"
lake exe cache get || echo "Mathlib cache unavailable; Lake will build from source (slow)."
bash "$here/scripts/replay.sh"

if $want_lean4lean; then
  echo "== 3. Independent Lean4Lean kernel"
  checker="$work/lean4lean"
  # Re-fetch, reset and re-patch on every run, so an interrupted first run cannot leave a broken checkout.
  git init -q "$checker"
  git -C "$checker" fetch -q --depth=1 https://github.com/digama0/lean4lean.git "$lean4lean_commit"
  git -C "$checker" checkout -q --detach FETCH_HEAD
  git -C "$checker" reset -q --hard "$lean4lean_commit"
  git -C "$checker" clean -qfd -e .lake
  git -C "$checker" apply "$here/patches/lean4lean-cleanup.diff"
  (cd "$checker" && ELAN_TOOLCHAIN=leanprover/lean4:v4.29.1 lake build lean4lean)
  LEAN_NUM_THREADS=1 LEAN4LEAN="$checker/.lake/build/bin/lean4lean" bash "$here/scripts/lean4lean.sh"
fi

if $want_full; then
  echo "== 4. Full ETP library build with the patch"
  lake build equational_theories
fi
echo "All requested checks passed."
