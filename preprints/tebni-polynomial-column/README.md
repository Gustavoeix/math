# Tebni’s polynomial-column conjecture · OEIS A355259

**Unconditionally verified in Lean 4.19.0 and Mathlib v4.19.0.**

Manuscript author Gustavo Souza Gonçalves · Research model GPT 6.2 Astra

For every natural number k, a unique rational polynomial of degree at most k interpolates the values A(n,k+1) for n from 0 through k. That polynomial generates the entire column. Every coefficient is a nonnegative integer, its degree is k and its leading coefficient is k+1.

[Spec.lean](../../lean/tebni-polynomial-column/Spec.lean) defines the array by formal power series and the interpolant by its data. [Proof.lean](../../lean/tebni-polynomial-column/Proof.lean) proves the original assertion as `Tebni.tebni : Tebni.Conjecture`. In particular, `Tebni.column` states

```lean
theorem column (k n : ℕ) : (p k).eval (n : ℚ) = A n (k+1)
```

For example, row 2 lists 14, 12, 3 in ascending powers. Its polynomial gives 77 at n = 3, beyond the three interpolation nodes.

## Reproduce

From this directory, with elan and Git installed, run

```sh
lake build
lake env lean -DwarningAsError=true Spec.lean
lake env lean -DwarningAsError=true Proof.lean
```

The final command prints the axiom audits. The repository workflow in `.github/workflows/a355259.yml` uses lean-action and enables lean4checker. For local replay with the matching v4.19.0 checker, run `lake env /path/to/lean4checker -v Spec Proof`.

[Audit](../../lean/tebni-polynomial-column/AUDIT.md) · [Local verification log](../../lean/tebni-polynomial-column/verification.txt) · [Original manuscript](original/proof.md) · [Supplementary verifier](original/verify.py)

The [A355259](https://oeis.org/A355259) conjecture is attributed to Mélika Tebni. This project makes no priority claim and does not address the divisibility conjectures in [A355257](https://oeis.org/A355257).

[Lean project and audit material](../../lean/tebni-polynomial-column/).
