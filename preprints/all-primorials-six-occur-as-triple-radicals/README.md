# A374916

**Lean 4.33.1 verified.** Escolha gulosa concreta, níveis de suporte e existência de cada primorial desde 6, sem reivindicar a conjectura de bijeção.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/all-primorials-six-occur-as-triple-radicals/verify.py)
- [A374916.lean](../../lean/all-primorials-six-occur-as-triple-radicals/A374916.lean)
- [A374916.log](../../lean/all-primorials-six-occur-as-triple-radicals/A374916.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/all-primorials-six-occur-as-triple-radicals/).
