# Erdős–Selfridge 647 | Checkpoint 012

Problema em https://www.erdosproblems.com/647. Seja τ a contagem de divisores positivos e F(n) o máximo de m+τ(m)−n para 1≤m<n. Procura-se n>24 com F(n)≤2.

## Equivalência e dinâmica

Ao incluir m=n no máximo, F(n+1)=max(F(n)−1,τ(n)−1).
Se F(n)≤2 e n>24, então τ(n−1)≤3. Logo n−1 é primo ou quadrado de primo. No segundo caso o primo é ímpar e 8 divide n−2>8, dando pelo menos cinco divisores (1,2,4,8,n−2), impossível. Assim n−1 é primo ímpar. O inteiro par n−2>4 tem pelo menos quatro divisores (1,2,(n−2)/2,n−2). Portanto F(n−1)≥3 e a recorrência força igualdade. Reciprocamente um primo p>23 com F(p)=3 dá F(p+1)=2.

Se d divide x e d²<x, os divisores e de d e os respectivos x/e são disjuntos, logo τ(x)≥2τ(d). Para n>360360²+24 com F(n)≤2, segue que 360360 divide n. O script Python começa por M=1 e, em cada passo M→pM, verifica para cada 1≤r<p um k entre 1 e 24 com 2τ(mdc(rM−k,pM))>k+2. Isto exclui n≡rM módulo pM. Também enumera as classes que passam no teste análogo módulo 2520 para 60 deslocamentos quando n>2520²+60. Para F≤3 sobram 0 e −1, para F≤4 sobram 0,1260,−2,−1. São condições necessárias.

Como 6 divide n−6, τ(n−6)≥8. Para 0≤j≤5, usar m=n−6 dá F(n−j)≥2+j, e a recorrência dá o limite inverso. Por fim τ(n)≥2τ(360360)=384, logo F(n+1)≥383. A busca finita abaixo garante que qualquer solução acima de 24 ultrapassaria o limiar usado.

## Reprodução em Linux com GCC e Python 3.8+

    python3 verify_647.py
    g++ -O3 -std=c++17 erdos647_valleys.cpp -o valleys
    ./valleys 4 1000000000000000
    ./valleys 6 10000000000000
    g++ -O3 -std=c++17 erdos647_crosscheck.cpp -o check
    ./check 4
    ./check 6

Os limites superiores são inclusivos. Para B=4 até 10^15, há 32 índices n≥2 com F≤B, o último é 120. Para B=6 até 10^13 são 84, o último é 1078. O Python confere diretamente até 1079.

Os programas calculam a faixa inicial por crivo e recorrência ou máximo acumulado até antes de 10^7 ou 8·10^6. Depois excluem classes com d=mdc(n−k,M) pelo lema acima, mantendo d²<n−k. Acima de 10^10 também usam d=p·mdc(n−k,M)≤99999 quando p não divide M e p divide n−k. Cada máscara representa os índices de uma progressão que escapam a esse teste. Para os restantes, extraem potências completas de primos de n−k=uz. Como u e z são coprimos, τ(u) vezes 2 se z>1, ou τ(u) se z=1, é um limite inferior. Basta superar k+B em um deslocamento. Qualquer índice não excluído nessa faixa seria impresso.

Na ordem B=4,6, valleys usou 1968 e 43757 classes módulo 116396280. O segundo programa usou módulo 140900760 e examinou individualmente 4650090 e 9140846 candidatos após os filtros. Ambos deram unresolved 0 em cada execução. As implementações compartilham o lema. Não há certificação formal nem conclusão para o intervalo infinito.
