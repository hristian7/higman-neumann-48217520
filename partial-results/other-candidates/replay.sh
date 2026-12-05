#!/usr/bin/env bash
# Run from the patched ETP checkout after the submission module builds.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
sources="$PWD/equational_theories/ManuallyProved/HigmanNeumann48217520"
environment=$(lake env printenv LEAN_PATH)
python3 "$here/../bonus.py" data/Higman-Neumann.json
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$here/SiblingRows.lean" "$here/SiblingRelations.lean" "$build/"
python3 "$here/prepare_sibling.py" "$sources" "$build"
cd "$build"
export LEAN_PATH="$build:$environment"
for module in SiblingRows SiblingIsotope SiblingGroupForm SiblingRelations; do
  echo "Strict compile $module"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$module.olean" "$module.lean"
done
printf '%s\n' 'import SiblingIsotope' 'import SiblingGroupForm' \
  '#print axioms OpenHN.Bonus.bijections_of_finite' \
  '#print axioms OpenHN.Bonus.candidate_group_isotope_functions' \
  '#print axioms OpenHN.Bonus.candidate_has_automorphisms' | lean --stdin
