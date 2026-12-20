# A119537

**Lean 4.33.1 verified.** Posto, anulação universal para n≥8 e sete determinantes iniciais em inteiros.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/vanishing-determinants-matrices-denumerants/verify.py)
- [A119537Rank.lean](../../lean/vanishing-determinants-matrices-denumerants/A119537Rank.lean)
- [A119537Bases.lean](../../lean/vanishing-determinants-matrices-denumerants/A119537Bases.lean)
- [A119537Rank.log](../../lean/vanishing-determinants-matrices-denumerants/A119537Rank.log)
- [A119537Bases.log](../../lean/vanishing-determinants-matrices-denumerants/A119537Bases.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/vanishing-determinants-matrices-denumerants/).
