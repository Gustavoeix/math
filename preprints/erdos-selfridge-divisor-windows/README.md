# Erdős–Selfridge 647

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Problem](https://www.erdosproblems.com/647)

The question for n > 24 remains unresolved here. The sixteen stages include conditional constructions, finite exclusions and asymptotic arguments for review. The manuscript reconstructs stages 1–9 from available research records. Original standalone transcripts of these stages were unavailable. The later working notes are preserved in Portuguese.

| Stages | Argument or evidence |
|---|---|
| 1–4 | [Divisor pairing and residue audit](verify.py) |
| 5–6 | [415 signatures and conditional window construction](erdos647_check.py) · [Square exclusions](signatures.py) |
| 7 | [First survivors](erdos647_windows.py) · [Output](windows.txt) |
| 8 | [Sparse test sets](erdos647_sparse.py) · [Output](sparse.txt) |
| 9 | [Joint exclusions](erdos647_joint.py) · [Output](joint.txt) |
| 10 | [Asymptotic reduction](erdos647_checkpoint010.md) |
| 11 | [Initial prime supports](erdos647_checkpoint011.md) |
| 12 | [Dynamics and build instructions](LEIA-ME-647.md) · [First sieve](erdos647_valleys.cpp) · [Second sieve](erdos647_crosscheck.cpp) · [Small checks](verify_647.py) |
| 13 | [Smooth divisors](erdos647_checkpoint013.md) |
| 14 | [Prime predecessors](erdos647_checkpoint014.md) |
| 15 | [Density estimate](erdos647_checkpoint015.md) |
| 16 | [Spacing and progressions](erdos647_checkpoint016.md) · [Checks](verify.py) |

Run each Python file with Python 3.11 or later and SymPy, with assertions enabled. The window and signature searches also invoke GNU C++17. For stage 12, use verify.py for the combined small checks of stages 12 and 16. Large searches may take several minutes. No computation here establishes the infinite statement.
