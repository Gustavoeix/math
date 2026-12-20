# Reproducible formal audit
Lean: leanprover/lean4:v4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
Mathlib: v4.33.1 (0df444a360eaa60ab8c11dca51a86af692955474).

Use the pinned Lean release and check out exactly the Mathlib commit above. Set LEAN_BIN to the directory containing lean and lake, and MATHLIB_DIR to the checkout.
From MATHLIB_DIR, run lake exe cache get for the imported Mathlib modules. For a minimal per-package import list, use the following in the directory with the extracted formal sources:
  grep -h '^import Mathlib\.' A*.lean | awk '{print $2}' | sort -u
Run bash replay.sh. It rebuilds .olean dependencies in order and audits the checked declarations. The optional replay-leanchecker-control.sh performs an additional same-kernel environment replay of the A134460 control. No unverified draft is included in the verified replay.
