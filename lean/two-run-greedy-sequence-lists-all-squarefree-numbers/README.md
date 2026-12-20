# A338444

**Lean 4.33.1 verified.** Sequência original gulosa inclusa: bloco inicial, corridas de dois, escolha mínima, injetividade e cobertura dos livres de quadrados.

- [Article (PDF)](../../preprints/two-run-greedy-sequence-lists-all-squarefree-numbers/paper.pdf) · [LaTeX](../../preprints/two-run-greedy-sequence-lists-all-squarefree-numbers/paper.tex) · [First-page preview](../../preprints/two-run-greedy-sequence-lists-all-squarefree-numbers/showcase.png)
- [Lean replay script](verify.py)
- [A338444Bridge.lean](A338444Bridge.lean)
- [A338444Bridge.log](A338444Bridge.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
