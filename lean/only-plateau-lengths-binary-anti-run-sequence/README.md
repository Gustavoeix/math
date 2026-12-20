# A384890

**Lean 4.33.1 verified.** Formalização do contador binário e comprimentos maximais exatamente 1, 2, 3.

- [Article (PDF)](../../preprints/only-plateau-lengths-binary-anti-run-sequence/paper.pdf) · [LaTeX](../../preprints/only-plateau-lengths-binary-anti-run-sequence/paper.tex) · [First-page preview](../../preprints/only-plateau-lengths-binary-anti-run-sequence/showcase.png)
- [Lean replay script](verify.py)
- [A384890.lean](A384890.lean)
- [A384890.log](A384890.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
