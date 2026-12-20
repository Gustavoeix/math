# A165300

**Lean 4.33.1 verified.** Minimalidade gulosa, transições e alinhamento dos dígitos.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/four-digit-transitions-greedy-alternating-sequence/verify.py)
- [A165300.lean](../../lean/four-digit-transitions-greedy-alternating-sequence/A165300.lean)
- [A165300.log](../../lean/four-digit-transitions-greedy-alternating-sequence/A165300.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/four-digit-transitions-greedy-alternating-sequence/).
