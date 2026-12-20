# A167234

**Lean 4.33.1 verified.** Mínimo original, valores 1 e 2 únicos e fibras infinitas para cada k≥3 (todos os casos compostos incluídos).

- [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [First-page preview](showcase.png)
- [Lean replay script](../../lean/infinite-fibres-least-modulus-separating-divisors-integer/verify.py)
- [A167234.lean](../../lean/infinite-fibres-least-modulus-separating-divisors-integer/A167234.lean)
- [A167234.log](../../lean/infinite-fibres-least-modulus-separating-divisors-integer/A167234.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.

[Lean project and audit material](../../lean/infinite-fibres-least-modulus-separating-divisors-integer/).
