# Auditoria de Hussain · OEIS A399993

Este resumo foi preparado para a publicação no GitHub com base no [registro original](verification.txt).

O teorema `Hussain.refutation` refuta a conjectura em n = 365. A exclusão de todos os inteiros positivos menores que 50160 usa o produto das contribuições 2e+1 dos expoentes primos. A prova de correção da busca está em [Proof.lean](Proof.lean).

As raízes 240240, 583440 e 789360 produzem quadrados em progressão aritmética, cada qual com 2187 divisores. O termo central 340402233600 é menor que 425208326400. A prova não determina o termo mínimo exato nem o primeiro índice de falha.

Lean 4.19.0 e Mathlib v4.19.0. O registro documenta a compilação, as seis consultas de axiomas e a execução de lean4checker. A refutação usa apenas `propext`, `Classical.choice` e `Quot.sound`. O certificado Python não fornece axiomas à prova.
