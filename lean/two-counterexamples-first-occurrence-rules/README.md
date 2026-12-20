# A245690

**Lean 4.33.1 verified.** Dois contraexemplos, primeira ocorrência mínima e não primorial.

- [Article (PDF)](../../preprints/two-counterexamples-first-occurrence-rules/paper.pdf) · [LaTeX](../../preprints/two-counterexamples-first-occurrence-rules/paper.tex) · [First-page preview](../../preprints/two-counterexamples-first-occurrence-rules/showcase.png)
- [Exact finite verifier](verify.py) (does not replace the Lean proof)
- [Lean replay script](verify_lean.py)
- [A245690.lean](A245690.lean)
- [A245690.log](A245690.log)

Install Lean 4.33.1 and, if the source imports Mathlib, check out [Mathlib 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and prepare its build cache. Then run `python3 verify_lean.py --mathlib /path/to/mathlib` (omit the argument if no Mathlib imports are required). The replay checks the exit status and reported axioms.
