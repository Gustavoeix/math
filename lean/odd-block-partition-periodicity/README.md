# A006154

**Lean 4.33.1 verified.** Periodicidade eventual, definição pela série formal; exigir também a cota explícita do artigo.

- [Article (PDF)](../../preprints/odd-block-partition-periodicity/paper.pdf) · [LaTeX](../../preprints/odd-block-partition-periodicity/paper.tex) · [First-page preview](../../preprints/odd-block-partition-periodicity/showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](verify_lean.py)
- [A006154.lean](A006154.lean)
- [A006154.log](A006154.log)
- [Previous manuscript and verifier](../../preprints/odd-block-partition-periodicity/previous/)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
