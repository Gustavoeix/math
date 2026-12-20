# A119251

**Lean 4.36.0 verified.** Contagem inclusiva no corte real, assíntota da enumeração crescente original e constante zeta literal certificadas numa única execução Lean 4.36.0; nenhum insumo analítico externo assumido.

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/asymptotic-integers-one-unitary-prime-divisor/verify.py)
- [A119251Exact436.lean](../../lean/asymptotic-integers-one-unitary-prime-divisor/A119251Exact436.lean)
- [A119251Exact436.log](../../lean/asymptotic-integers-one-unitary-prime-divisor/A119251Exact436.log)

Install Lean 4.36.0 and, if the source imports Mathlib, check out [Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/asymptotic-integers-one-unitary-prime-divisor/).
