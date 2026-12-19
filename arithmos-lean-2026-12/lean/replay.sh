#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="${LEAN_BIN:-$HERE/toolchain/bin}:$PATH"
export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$HERE/xdg}"
MATHLIB="${MATHLIB_DIR:-$HERE/mathlib}"
lean --version | tee "$HERE/replay-toolchain.log"
grep -q 'version 4.33.1' "$HERE/replay-toolchain.log"
if [[ ! -d "$MATHLIB" ]]; then
  echo 'Restore the pinned Mathlib checkout before replaying the Mathlib sources.' >&2
  exit 2
fi
python - "$HERE" <<'PY2' | while IFS= read -r name; do
import json,sys,pathlib
r=pathlib.Path(sys.argv[1]); seen=set()
for a in json.loads((r/'manifest.json').read_text()):
    if a['lean']!='4.33.1': continue
    for f in a['files']:
        if f.endswith('.lean') and f not in seen:
            print(f)
            seen.add(f)
PY2
  cd "$HERE"
  base="${name%.lean}"
  if grep -Eq '^import (Mathlib|A[0-9])' "$name"; then
    (cd "$MATHLIB"; lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"' _ "$HERE" "$base") | tee "$HERE/replay-$base.log"
  else
    lean -o "$base.olean" "$name" | tee "$HERE/replay-$base.log"
  fi
  if grep -Eq 'sorryAx|error:|native_decide' "$HERE/replay-$base.log"; then exit 1; fi
  grep -Eq 'depends on axioms|does not depend on any axioms' "$HERE/replay-$base.log"
done
