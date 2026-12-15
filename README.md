# Projetos de teoria dos números em Lean 4

Gustavo Souza Gonçalves

## Paper Showcase

<table>
<tr>
<td width="50%" valign="top"><a href="A399993/paper.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="assets/papers/A399993-card-dark.png"><source media="(prefers-color-scheme: light)" srcset="assets/papers/A399993-card-light.png"><img src="assets/papers/A399993-card-light.png" alt="First page of A Counterexample to Hussain's Minimum-Square Conjecture" width="100%"></picture></a><br><strong>A Counterexample to Hussain's Minimum-Square Conjecture</strong><br><a href="https://oeis.org/A399993">OEIS A399993</a> · <a href="A399993/paper.pdf">PDF</a><br><em>Lean-verified disproof</em><br>At n = 365, an explicit arithmetic progression of squares has a middle term strictly smaller than the conjectured minimum. The constrained minimum and refutation are formally verified in Lean.</td>
<td width="50%" valign="top"><a href="A355259/paper.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="assets/papers/A355259-card-dark.png"><source media="(prefers-color-scheme: light)" srcset="assets/papers/A355259-card-light.png"><img src="assets/papers/A355259-card-light.png" alt="First page of Tebni's Polynomial-Column Conjecture for a Logarithmic Generating Function" width="100%"></picture></a><br><strong>Tebni's Polynomial-Column Conjecture for a Logarithmic Generating Function</strong><br><a href="https://oeis.org/A355259">OEIS A355259</a> · <a href="A355259/paper.pdf">PDF</a><br><em>Lean-verified proof</em><br>An explicit rising-factorial formula recovers the entire polynomial column from its interpolation data. The original conjecture is unconditionally verified in Lean.</td>
</tr>
<tr>
<td width="50%" valign="top"><a href="A260960/paper.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="assets/papers/A260960-card-dark.png"><source media="(prefers-color-scheme: light)" srcset="assets/papers/A260960-card-light.png"><img src="assets/papers/A260960-card-light.png" alt="First page of Sun's Pythagorean Primitive-Root Conjecture under Dirichlet GRH" width="100%"></picture></a><br><strong>Sun's Pythagorean Primitive-Root Conjecture under Dirichlet GRH</strong><br><a href="https://oeis.org/A260960">OEIS A260960</a> · <a href="A260960/paper.pdf">PDF</a><br><em>Lean-verified reduction; additional hypotheses remain</em><br>A smoothed character sieve, exact interval certificates and finite searches reduce the conjecture to explicit remaining obligations. A complete proof under GRH alone is not yet formally verified.</td>
<td width="50%" valign="top"><a href="A379202/paper.pdf"><picture><source media="(prefers-color-scheme: dark)" srcset="assets/papers/A379202-card-dark.png"><source media="(prefers-color-scheme: light)" srcset="assets/papers/A379202-card-light.png"><img src="assets/papers/A379202-card-light.png" alt="First page of Hanna's Bilateral Reversion Conjecture Modulo Four" width="100%"></picture></a><br><strong>Hanna's Bilateral Reversion Conjecture Modulo Four</strong><br><a href="https://oeis.org/A379202">OEIS A379202</a> · <a href="A379202/paper.pdf">PDF</a><br><em>Manuscript; Lean verification not confirmed</em><br>A modulo-four coefficient classification gives a counterexample to the literal index relation and establishes a corrected relation in the manuscript.</td>
</tr>
</table>

## Verification Ledger

| Projeto | Resultado | Documentação |
| --- | --- | --- |
| [Hussain · A399993](A399993/) | Refutação formal em n = 365 | [Prova](A399993/Proof.lean) · [Auditoria](A399993/AUDIT.md) · [Registro](A399993/verification.txt) |
| [Sun · A260960](A260960/) | Redução formal com hipóteses adicionais em aberto | [Prova](A260960/Proof.lean) · [Auditoria](A260960/AUDIT.md) · [Registro](A260960/verification.txt) |
| [Tebni · A355259](A355259/) | Prova incondicional da conjectura das colunas polinomiais | [Prova](A355259/Proof.lean) · [Auditoria](A355259/AUDIT.md) · [Registro](A355259/verification.txt) |

Cada pasta formalizada contém um projeto independente com Lean e Mathlib 4.19.0. Execute `lake build` na pasta correspondente. O [workflow de A355259](.github/workflows/a355259.yml) executa a verificação a partir da raiz do repositório. Os workflows originais dos outros dois projetos estão arquivados nas respectivas subpastas.

A redução de Sun ainda requer as estimativas de caracteres, a certificação integral dos dados e da cobertura finita, a reciprocidade, os limites de pseudoquadrados e a hipótese analítica. Consulte a [lista de hipóteses](A260960/README.md).
