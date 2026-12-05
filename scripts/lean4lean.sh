#!/usr/bin/env bash
# Run from the patched ETP checkout after replay.sh, with LEAN4LEAN set.
set -euo pipefail

root=equational_theories.ManuallyProved.HigmanNeumann48217520
modules=(Target AuditPolicy Algebra InfiniteElementary FiniteRows IsotopeFunctions Isotope Twisted CenterDefs GroupForm AbelianElimination AbelianEndomorphisms CenterLift InnerGroup OuterGroup AllFinite Reverse)
names=()
for module in "${modules[@]}"; do names+=("$root.$module"); done
names+=(equational_theories.Equations.Basic "$root")
for ((offset = 0; offset < ${#names[@]}; offset += 4)); do
  batch=("${names[@]:offset:4}")
  printf 'Lean4Lean %s\n' "${batch[*]}"
  lake env "${LEAN4LEAN:?set the absolute path to the checker}" --exact "${batch[@]}"
done
