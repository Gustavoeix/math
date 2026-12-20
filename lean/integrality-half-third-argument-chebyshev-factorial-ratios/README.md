# A276100-A276101

**Lean 4.33.1 verified.** Integridade da função Gama real para os argumentos n/2, n/3 e n/5, sem hipóteses analíticas externas.

- [Article (PDF)](../../preprints/integrality-half-third-argument-chebyshev-factorial-ratios/paper.pdf) · [LaTeX](../../preprints/integrality-half-third-argument-chebyshev-factorial-ratios/paper.tex) · [First-page preview](../../preprints/integrality-half-third-argument-chebyshev-factorial-ratios/showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](verify_lean.py)
- [A211417.lean](A211417.lean)
- [A276100Abstract.lean](A276100Abstract.lean)
- [A276100Full.lean](A276100Full.lean)
- [A211417.log](A211417.log)
- [A276100Abstract.log](A276100Abstract.log)
- [A276100Full.log](A276100Full.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
