#!/usr/bin/env bash
# Run from the patched ETP checkout with the pinned Lean and Lake on PATH.
set -euo pipefail

package=$(cd "$(dirname "$0")" && pwd)
upstream=02b063b67143a897f070803482691c820770501d
test "$(git rev-parse HEAD)" = "$upstream"
root=equational_theories.ManuallyProved.HigmanNeumann48217520
source_dir=${root//./\/}
sha256sum -c <<'HASH'
939f6315f69dfb8242f75b37388d14c398c5555e044c9d4565c765dbef084135  equational_theories/ManuallyProved/HigmanNeumann48217520/Target.lean
ed383c00be1bf6c98eb663a205861d93120176a7b4ddda0fffcf20ca7053b6f9  equational_theories/ManuallyProved/HigmanNeumann48217520/AllFinite.lean
HASH
lean --version
lake --no-cache build "+$root:olean"
modules=(Target AuditPolicy Algebra InfiniteElementary FiniteRows IsotopeFunctions Isotope Twisted CenterDefs GroupForm AbelianElimination AbelianEndomorphisms CenterLift InnerGroup OuterGroup AllFinite Reverse)
sources=()
names=(equational_theories.Equations.Basic)
for module in "${modules[@]}"; do
  sources+=("$source_dir/$module.lean")
  names+=("$root.$module")
done
sources+=("$source_dir.lean")
names+=("$root")

# The added lines in Basic.lean and in the root import are audited as well.
if rg -n '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|set_option)\b' "${sources[@]}"; then
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi
added=$(git -c color.ui=false diff --no-color --no-ext-diff -- equational_theories/Equations/Basic.lean equational_theories.lean |
  awk '/^\+/ && !/^\+\+\+/ { print substr($0, 2) }')
[ -n "$added" ] || { echo 'No added lines found in the ETP files; refusing to pass an empty scan.' >&2; exit 1; }
if rg -n '\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|set_option)\b' <<< "$added"; then
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi
echo 'Proof source scan passed.'
options=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for file in equational_theories/Equations/Basic.lean "${sources[@]}"; do
  echo "Strict compile $file"
  lake env lean "${options[@]}" "$file"
done
lake env leanchecker "${names[@]}"
echo 'Lean kernel replay passed.'

audit=$(mktemp)
trap 'rm -f -- "$audit"' EXIT
lake env lean "${options[@]}" --stdin < "$package/Audit.lean" | tee "$audit"
python3 -I - "$audit" <<'PY'
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
scope = 'HigmanNeumann48217520'
expected = {'propext', 'Classical.choice', 'Quot.sound'}
for theorem in ('Finite.Equation48217520_implies_Equation42323216',
                'Equation48217520_implies_Equation42323216_of_bijective'):
    match = re.search(rf"^'{re.escape(scope + '.' + theorem)}' depends on axioms: \[([^\]]*)\]$",
                      output, re.MULTILINE)
    assert match, theorem
    names = re.split(r',\s*', match[1].strip())
    assert len(names) == len(expected) and set(names) == expected, (theorem, names)
for bridge in ('candidate_iff', 'reference_iff', 'Equation42323216_implies_Equation48217520'):
    assert f"'{scope}.{bridge}' does not depend on any axioms" in output, bridge
PY
