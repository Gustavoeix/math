# A253253

**Lean 4.33.1 verified.** Permutação original decimal, e condição necessária e suficiente para a generalização em toda base e salto positivo.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/greedy-divisors-concatenations-arbitrary-bases/verify.py)
- [A253253.lean](../../lean/greedy-divisors-concatenations-arbitrary-bases/A253253.lean)
- [A253253General.lean](../../lean/greedy-divisors-concatenations-arbitrary-bases/A253253General.lean)
- [A253253.log](../../lean/greedy-divisors-concatenations-arbitrary-bases/A253253.log)
- [A253253General.log](../../lean/greedy-divisors-concatenations-arbitrary-bases/A253253General.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/greedy-divisors-concatenations-arbitrary-bases/).
