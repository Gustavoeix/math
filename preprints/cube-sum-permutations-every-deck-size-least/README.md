# A006063

**Lean 4.33.1 verified.** Todos os tamanhos ≥173; classificação menor, bijeção, a(172) inadmissível e fórmula da enumeração.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](../../lean/cube-sum-permutations-every-deck-size-least/verify_lean.py)
- [A006063.lean](../../lean/cube-sum-permutations-every-deck-size-least/A006063.lean)
- [A006063.log](../../lean/cube-sum-permutations-every-deck-size-least/A006063.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/cube-sum-permutations-every-deck-size-least/).
