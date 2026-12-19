# Supplementary analytic bridge: isolated Lean 4.36.0 environment

- Lean toolchain: leanprover/lean4:v4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- Mathlib4 tag v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Upstream: https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/LSeries/WeakPNT.lean
- This is separate from the 4.33.1 certificate replay. It contributes only the stated analytic steps and does not count an article as completely verified.
- Install the pinned toolchain and checkout in a separate directory. From that Mathlib checkout, use lake exe cache get Mathlib.NumberTheory.LSeries.WeakPNT Mathlib.Analysis.Normed.Group.Tannery. Then run lake env lean /absolute/path/A316348PNTBridge.lean.
- The exact local finite-interval prime count for A316348 still needs the pair-selection/Brun–Titchmarsh bound. The A119251 asymptotic still needs domination, summability, tail, Euler-product constant, and inversion. The eventual fixed-ratio prime window here is not a replacement for the explicit varying prime window for A182749, nor for Dusart's explicit inequalities in A111499.

In this exact checkout the upstream PNT/AP, ordinary PNT and eventual fixed prime gap all replayed with only propext, Classical.choice and Quot.sound. The supplement itself also replayed every listed theorem with those three axioms: explicit fixed-class interval normalization, excluding finitely many primes, pointwise head term, actual uniform domination of the head, and Tannery head limit under only reciprocal summability. Logs are PNTUpstreamControlModule.log and A316348PNTBridgeModule.log. For main-package integration, use the same 4.36+ environment and either append the consuming theorem in this module/namespace or make dependencies public imports before promoting these private-section checked declarations to a public interface. The four manuscripts remain partially verified rather than counted as complete.

## Complete A119251 certificate
A119251Exact436.lean now verifies the literal one-simple-prime predicate, real cutoff via natural floor, full ordinary PNT argument (dominated head and vanishing tail in the same kernel), exact one-based enumeration asymptotic and literal zeta coefficient. Run replay436.sh with LEAN436_BIN and MATHLIB436_DIR for the pinned checkout above. A119251Exact436.log is the actual exit-zero run with no warning and only propext, Classical.choice, Quot.sound. This supersedes the earlier partial A119251 notes above, not the remaining A316348, A111499 and A182749 obligations.
