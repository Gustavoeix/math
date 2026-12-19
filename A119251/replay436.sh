#!/usr/bin/env bash
set -euo pipefail
H="$(cd "$(dirname "$0")" && pwd)"
export PATH="${LEAN436_BIN:-$H/toolchain/bin}:$PATH"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$H/xdg}"
M="${MATHLIB436_DIR:-$H/mathlib}"
[[ "$(git -C "$M" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
lean --version | grep 'version 4.36.0'
(
  cd "$M"
  lake exe cache get $(sed -n 's/^import //p' "$H/A119251Exact436.lean")
  lake env bash -o pipefail -c '{ lean --version; lean "$1/A119251Exact436.lean"; } | tee "$1/A119251Exact436.log"' _ "$H"
)
! grep -Eq 'warning:|error:|sorryAx|native_decide|declaration uses' "$H/A119251Exact436.log"
for n in exact_count_limit exact_count_asymptotic exact_real_cutoff_asymptotic exact_enumeration_asymptotic exact_constant_literal; do
  grep -E "^'(_private\.A119251Exact436\.0\.)?A119251\.$n' (depends on axioms|does not depend on any axioms)" "$H/A119251Exact436.log"
done
