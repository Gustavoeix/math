# A276100-A276101

**Lean 4.33.1 verified.** Integridade da função Gama real para os argumentos n/2, n/3 e n/5, sem hipóteses analíticas externas.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/verify_lean.py)
- [A211417.lean](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A211417.lean)
- [A276100Abstract.lean](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A276100Abstract.lean)
- [A276100Full.lean](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A276100Full.lean)
- [A211417.log](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A211417.log)
- [A276100Abstract.log](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A276100Abstract.log)
- [A276100Full.log](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/A276100Full.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/integrality-half-third-argument-chebyshev-factorial-ratios/).
