# A Counterexample to Hussain's Minimum-Square Conjecture

**Gustavo Souza Gonçalves** · [OEIS A399993](https://oeis.org/A399993) · **Formally verified in Lean 4.19.0**

At n = 365, the least positive m coprime to 7·13·17 with τ(m²) = 729 is 50160. The conjecture therefore predicts 425208326400. The squares of 240240, 583440 and 789360 form a strictly increasing arithmetic progression with 2187 divisors each. Its middle term is 340402233600, strictly smaller than the prediction.

## What Lean proves

In Spec.lean, tau counts Mathlib's positive divisors. Admissible states the root conditions. Middles contains exactly the middle squares of the required progressions. Conjecture says that for every positive index and every least admissible root, the predicted square is the least member of Middles. Both minima use IsLeast, which includes membership and a lower bound.

Proof.lean proves Hussain.refutation directly. Neither the exact sequence value nor the first failing index is required. The current OEIS entry also records other counterexamples.

* tau_square identifies the divisor count with the product of 2e+1 over prime exponents e.
* checked is a kernel-verified finite certificate. sound proves that a successful check excludes every fitting product. For a nonempty set of prime factors it removes the least prime p, uses a lower bound q ≤ p and charges only q^e against the budget. Every exponent fits in 1 through 15 because 2^16 exceeds 50159. The next prime bound skips forbidden primes. A branch with positive budget and no fuel fails, so truncation cannot certify an invalid bound. The search supplies a sufficient certificate, with no assumption that a failed search produces a witness.
* exclusion applies sound to the actual prime factorization. minimum adds membership. Multiplicativity and the prime-power divisor formula establish the counts in minimum and witness.
* comparison and witness contradict the lower bound in the conjectured minimum.

## Reproduce

With elan and Git installed, run these commands from the project root.

```sh
lake exe cache get Mathlib.NumberTheory.ArithmeticFunction
lake build
lake env lean Spec.lean
lake env lean Proof.lean
```

The cache step is optional. The final command prints six axiom audits. The refutation depends only on propext, Classical.choice and Quot.sound. All computations use kernel reduction. No native_decide, external certificate assumption or custom axiom is used.

The local cache service returned HTTP 403. For verification, Lake used local source archives of the locked revisions via package overrides. ProofWidgets used its release JavaScript with automatic widget rebuilding disabled. Mathlib was built from source. verification.txt records that run and a second plain lake build with local path dependencies and identical Lean files. The local paths in the logs are build-time inputs only. The distributed manifest uses Git revisions. The GitHub workflow enables leanchecker through lean-action, which selects external lean4checker for this version. Local replay with lean4checker v4.19.0 succeeded. Hosted CI has not been run here.

## Sources

The original directory preserves the supplied Markdown manuscript, Python script and JSON certificate byte for byte. The script reproduced the JSON exactly. The historical verification sentence in the original is superseded by the status above and in manuscript.md. The archive supplied no separate typeset manuscript. Research model as supplied by the author — GPT 6.2 Astra.

[Lean project and audit material](../../lean/hussain-minimum-square-counterexample/).
