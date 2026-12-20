# A386577

**Lean 4.33.1 verified.** Contraexemplo de uma linha e família infinita por contagem de palavras de fatores. Fórmulas para três entradas da família e interpretação por Nat.primeFactorsList certificadas; fórmulas auxiliares para conteúdo binário arbitrário não são reivindicadas.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/verify_lean.py)
- [A386577.lean](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/A386577.lean)
- [A386577PrimeFamily.lean](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/A386577PrimeFamily.lean)
- [A386577.log](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/A386577.log)
- [A386577PrimeFamily.log](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/A386577PrimeFamily.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/nonunimodal-rows-prime-factor-adjacency-triangle/).
