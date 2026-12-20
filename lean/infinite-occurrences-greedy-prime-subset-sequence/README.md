# A237053

**Lean 4.33.1 verified.** Todos os valores não negativos exceto 2 aparecem infinitamente; 2 aparece só no índice zero. Inclui CRT e Dirichlet formalizados.

- [Article (PDF)](../../preprints/infinite-occurrences-greedy-prime-subset-sequence/paper.pdf) · [LaTeX](../../preprints/infinite-occurrences-greedy-prime-subset-sequence/paper.tex) · [First-page preview](../../preprints/infinite-occurrences-greedy-prime-subset-sequence/showcase.png)
- [Lean replay script](verify.py)
- [A237053.lean](A237053.lean)
- [A237053.log](A237053.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
