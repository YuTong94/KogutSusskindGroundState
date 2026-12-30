#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LC_ALL=C
lean --version
shopt -s globstar nullglob
modules=(KSVacuum/**/*.lean)
readers=(paper/CheckPinnedGap.lean paper/CheckUniformGap.lean paper/theorem1/Threshold.lean)
(( ${#modules[@]} > 0 ))
imports=()
for src in "${modules[@]}"; do
  module=${src%.lean}
  imports+=("import ${module//\//.}")
done
diff -u <(printf '%s\n' "${imports[@]}" | sort) <(sort KSVacuum.lean)
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)([^[:alnum:]_]|$)' KSVacuum.lean "${modules[@]}" "${readers[@]}"; then
  echo "Forbidden declaration, placeholder or proof shortcut" >&2
  exit 1
else
  [[ $? == 1 ]]
fi
lake --no-build query +KSVacuum:transImports >/dev/null
lake --fail-fast build
# The aggregate above imports all the library modules used by the manuscript checks.
for src in "${readers[@]}"; do
  echo "Checking $src"
  lake env lean -DwarningAsError=true "$src"
done
lake env lean -DwarningAsError=true tools/Audit.lean
lake env lean -DwarningAsError=true --run tools/KernelReplay.lean
