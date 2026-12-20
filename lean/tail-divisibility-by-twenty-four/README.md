# A390836

**Lean 4.33.1 verified.** Prefixo filtrado exato e toda a cauda divisível por 24.

- [Article (PDF)](../../preprints/tail-divisibility-by-twenty-four/paper.pdf) · [LaTeX](../../preprints/tail-divisibility-by-twenty-four/paper.tex) · [First-page preview](../../preprints/tail-divisibility-by-twenty-four/showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](verify_lean.py)
- [A390836.lean](A390836.lean)
- [A390836.log](A390836.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
