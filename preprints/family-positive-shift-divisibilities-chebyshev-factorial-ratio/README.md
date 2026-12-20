# A211417

**Lean 4.33.1 verified.** Divisibilidade universal e constante exata por MMC.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](../../lean/family-positive-shift-divisibilities-chebyshev-factorial-ratio/verify_lean.py)
- [A211417.lean](../../lean/family-positive-shift-divisibilities-chebyshev-factorial-ratio/A211417.lean)
- [A211417.log](../../lean/family-positive-shift-divisibilities-chebyshev-factorial-ratio/A211417.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/family-positive-shift-divisibilities-chebyshev-factorial-ratio/).
