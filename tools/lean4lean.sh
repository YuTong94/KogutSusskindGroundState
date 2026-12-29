#!/usr/bin/env bash
# Run from a built checkout. Use the project toolchain and search path.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(
  cd third_party/lean4lean
  lake --no-build query +Main:transImports >/dev/null
  lake --fail-fast build lean4lean
)
lake env third_party/lean4lean/.lake/build/bin/lean4lean
