#!/usr/bin/env bash
# Put Lean 4.34.1 on PATH. Use the pinned one-label Mathlib environment.
# Set LEAN_PROJECT to its Lake project or MATHLIB_PATH to the project's LEAN_PATH.
set -euo pipefail
script_dir=$(cd "$(dirname "$0")" && pwd)
project=${LEAN_PROJECT:-"$script_dir"}
if [[ -z "${MATHLIB_PATH:-}" ]]; then
  MATHLIB_PATH=$(cd "$project" && lake env printenv LEAN_PATH | python3 -I -S -c 'import os,sys
print(os.pathsep.join(os.path.abspath(p) for p in sys.stdin.read().strip().split(os.pathsep) if p))')
fi
cd "$script_dir"
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.34.1,"* ]] || exit 1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$MATHLIB_PATH"
lean -DwarningAsError=true -o "$out/Bridge.olean" Bridge.lean | tee "$out/log"
for thm in full_rank bridge_bound rectangular_bound; do
  grep -Fx "'ArithmeticBroadcast.Bridge.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/log" >/dev/null
done
leanchecker -v Bridge
echo 'Verified the two-sided matrix bound.'
