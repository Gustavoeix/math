# A377113

**Lean 4.33.1 verified.** Identidades exatas no modelo algébrico e nenhum termo divisível por 167.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](../../lean/prime-missing-divisors/verify_lean.py)
- [A377113.lean](../../lean/prime-missing-divisors/A377113.lean)
- [A377113.log](../../lean/prime-missing-divisors/A377113.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/prime-missing-divisors/).
