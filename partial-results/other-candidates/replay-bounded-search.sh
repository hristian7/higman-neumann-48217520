#!/usr/bin/env bash
# Run from the pinned ETP checkout. Needs GAP with SmallGrp and AutPGrp,
# plus Python 3 and a C++17 compiler.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
data="$PWD/data/Higman-Neumann.json"
work=$(mktemp -d)
printf 'Search files and any witness tables will be retained in %s\n' "$work"
python3 "$here/abelian-sibling.py" "$data" "$work/abelian-witness.json"
python3 "$here/prepare-laws.py" "$data" >"$work/laws"
python3 "$here/translation-spines.py" "$data"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/group-scan.cpp" -o "$work/group-scan"
cd "$work"
"${GAP:-gap}" -q -b -c 'GroupScanLimit := 48;;' "$here/small-groups.g" >gap.log 2>&1
rg -q '^Complete\.$' gap.log
printf 'order\tsmallgroup_id\tabelian\tautomorphisms\tequation\tfull_table_checks\tcandidate_tables\tconjugation_rejections\n'
for file in group-*.txt; do
  ./group-scan laws "$file" 2>>counterexample-or-error.log
done
python3 "$here/sibling-relations.py"
