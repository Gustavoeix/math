# Projetos de teoria dos números em Lean 4

Gustavo Souza Gonçalves

| Projeto | Resultado | Documentação |
| --- | --- | --- |
| [Hussain · A399993](A399993/) | Refutação formal em n = 365 | [Prova](A399993/Proof.lean) · [Auditoria](A399993/AUDIT.md) · [Registro](A399993/verification.txt) |
| [Sun · A260960](A260960/) | Redução formal com hipóteses adicionais em aberto | [Prova](A260960/Proof.lean) · [Auditoria](A260960/AUDIT.md) · [Registro](A260960/verification.txt) |
| [Tebni · A355259](A355259/) | Prova incondicional da conjectura das colunas polinomiais | [Prova](A355259/Proof.lean) · [Auditoria](A355259/AUDIT.md) · [Registro](A355259/verification.txt) |

Cada pasta contém um projeto independente com Lean e Mathlib 4.19.0. Execute `lake build` na pasta correspondente. O [workflow de A355259](.github/workflows/a355259.yml) executa a verificação a partir da raiz do repositório. Os workflows originais dos outros dois projetos estão arquivados nas respectivas subpastas.

A redução de Sun ainda requer as estimativas de caracteres, a certificação integral dos dados e da cobertura finita, a reciprocidade, os limites de pseudoquadrados e a hipótese analítica. Consulte a [lista de hipóteses](A260960/README.md).
