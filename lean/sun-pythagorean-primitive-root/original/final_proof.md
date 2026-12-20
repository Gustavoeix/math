# PROJECT PYTHAGORAS — demonstração por escala e peneira de caracteres

**Enunciado (Sun, OEIS A260960).** Para cada primo p>7 existem inteiros positivos a,b,c<p com a²+b²=c² e ord_p(ab/2)=p−1.

**Dependências.** A demonstração abaixo estabelece GRH para funções L de Dirichlet ⇒ enunciado de Sun, utilizando também certificados finitos e tabelas publicadas de pseudoquadrados. A GRH de Dirichlet foi anunciada como formalmente demonstrada em 20/11/2026, com verificações externas independentes citadas abaixo. Não reproduzimos localmente essa formalização nem formalizamos a dedução de Sun em Lean. A revisão desta dedução é assistida e não constitui revisão acadêmica independente.

## 1. Construção
Para p>2.000.000 seja r o menor não resíduo quadrático positivo. Se r é ímpar, sejam m=(r+1)/2, n=(r−1)/2. Ambos têm símbolo de Legendre +1. O triângulo (r,2mn,m²+n²) tem área A=rmn, de símbolo −1; c=(r²+1)/2 é sua hipotenusa. Se r=2, escolha (5,12,13) ou (8,15,17): as áreas 30 e 60 têm símbolos opostos e não nulos. Assim c≤max(17,(r²+1)/2). Defina H=floor((p−1)/c). Para 1≤t≤H, o triângulo escalado tem área At² e todos os lados positivos menores que p. Escreva Q para o conjunto de divisores primos ímpares de p−1. Como At² não é quadrado, basta que ele não seja uma q-ésima potência para cada q∈Q, pelo critério de ordem em um grupo cíclico.

## 2. Peneira suavizada
Seja E⊆Q, T=Q\E, s=|T|, W=2^|E|, θ(E)=produto de (1−1/q) em E. Para H≥1 atribua peso 2(1−t/(H+1)) a t=1,...,H; a soma dos pesos é H. O indicador de não ser q-ésima potência é (1−1/q)(1−(1/(q−1))Σ_{ord χ=q}χ(x)). Para uma combinação não vazia dos caracteres de ordens primas ímpares distintas, o produto ψ tem ordem ímpar não trivial; ψ² também é não principal e par. Sua soma ponderada é limitada em módulo por √p: de fato, o peso simétrico w(u)=1−|u|/(H+1) em −H≤u≤H e zero fora é a autocorrelação do indicador de [0,H], dividida por H+1. Como c≥5, 2H<p; não há sobreposição circular. A transformada de Fourier não normalizada de w é não negativa e soma p w(0)=p. Pela inversão e pela magnitude √p das somas de Gauss não principais, |Σ w(u)ψ²(u)|≤√p. A paridade de ψ² e seu valor zero em 0 dão exatamente a soma ponderada positiva em t.

Se C_E é a contagem ponderada dos t que passam os testes de E, a expansão acima fornece |C_E/θ(E)−H|≤(W−1)√p, pois a massa absoluta não principal dos coeficientes normalizados é W−1. Para q∈T, |C_{E+q}−θ(q)C_E|≤θ(E)θ(q)W√p: somente termos com fator de ordem q contribuem à diferença. Quando s≥1, δ=1−Σ_{q∈T}1/q>0 e Σ θ(q)=s−1+δ. A desigualdade de união C_Q≥Σ C_{E+q}−(s−1)C_E é pontual e permanece válida com pesos positivos. Daí C_Q/θ(E)≥δ H−[W(s−1+2δ)−δ]√p. Se s=0, basta a primeira estimativa. Portanto é suficiente H>C√p, com C=W((s−1)/δ+2)−1 para s≥1, ou C=W−1 para s=0. A positividade garante a existência de um t válido.

## 3. Certificado uniforme em intervalos
Escreva P_i para o i-ésimo primo ímpar. Se |Q|=k, os fatores ordenados q_i satisfazem q_i≥P_i e p≥2Π_{i≤k}P_i+1. Para cada k, escolha o tamanho j do núcleo E como o que minimiza o coeficiente C_k calculado com P_1,...,P_k e δ>0 (ou j=k). Para fatores reais, o mesmo j dá δ pelo menos tão grande e o coeficiente não maior. Para p∈[lo,hi) com r≤R, ponha c0=max(17,floor((R²+1)/2)), P=max(lo,2Π P_i+1). Então c≤c0, H≥(p−c0−1)/c0. A função (p−c0−1)/√p cresce para p>0. Portanto P>c0+1 e (P−c0−1)²>c0² C_k² P implicam H>C_k√p, uniformemente. Basta testar k tais que 2Π P_i+1<hi. Os scripts geram os primos ímpares por divisão de teste e efetuam as comparações em frações exatas; a lista de primos até 499 é mais que suficiente (seu primorial excede 10^74).

## 4. Faixa finita
Até 2 milhões, `verify_prefix.py` e `verify_scale_tail.py` enumeraram e verificaram 148929 primos elegíveis, com testemunhas explícitas. Até 10^9, `medium_pilot.cpp` enumerou por Eratóstenes segmentado os 50698601 primos adicionais. A peneira anterior certificou 50637260 deles; `verify_medium.py` recalculou a ordem multiplicativa de cada uma das 61341 testemunhas restantes e confirmou a contagem de primos. Todas as comparações são inteiras ou racionais exatas. Os coeficientes são gerados por `medium_certificate.py`.

Para [10^9,10^10), [10^10,10^11), [10^11,10^12), `gap_certificate.py` certifica a desigualdade do §3 respectivamente para R=37,61,109. Se r>R, (2/p)=1, logo p≡1 ou 7 mod 8. Defina x=p no primeiro caso e x=−p no segundo. Pela reciprocidade quadrática (x/q)=(q/p)=1 para cada primo ímpar q≤R; também x≡1 mod 8. Assim basta enumerar, por CRT, as classes em que x≡1 mod8 e x é resíduo quadrático não nulo módulo cada primo ímpar q≤23. `wheel_gap.cpp` constrói todas as classes, 142560 no módulo 892371480, varre os dois sinais e todos os blocos até 10^12, verifica as condições adicionais até R e testa primalidade por divisão pelos primos até 10^6. Todos os primos restantes, exatamente 95616, 11380 e 18 por intervalo, receberam testemunhas explícitas. `verify_wheel.py` verificou por outro algoritmo as 107014 testemunhas, unicidade, primalidade, identidade pitagórica, limites e ordem multiplicativa. A maior escala foi 23. As potências de 10 nas fronteiras não são primas. Produtos modulares no C++ usam inteiros de 128 bits; r é um primo da lista até 10^6 (a busca verificou r>R e encontrou uma escala válida para todos os casos). As testemunhas não são uma amostra; o CRT e a divisão de teste cobrem a totalidade dos casos excluídos pela desigualdade.

## 5. Ponte por pseudoquadrados
Denote por L_R o menor inteiro positivo não quadrado congruente a 1 mod 8 e resíduo não nulo para todos os primos ímpares até R. Denote por N_R o menor inteiro positivo n≡7 mod8 com (−n/q)=1 para os mesmos q. Se p>R e r>R, pela reciprocidade de §4, p≥L_R ou p≥N_R. Portanto p<min(L_R,N_R) implica r≤R. As tabelas 4.1 e 4.2 de Lukes, Patterson e Williams dão:

| lo | hi (exclusivo) | R | L_R | N_R |
|---:|---:|---:|---:|---:|
| 10^12 | 10^13 | 157 | 112434732901969 | 47375970146951 |
| 10^13 | 10^14 | 179 | 178936222537081 | 493092541684679 |
| 10^14 | 10^15 | 193 | 2854909648103881 | 1088144332169831 |
| 10^15 | 3×10^18 | 263 | 10198100582046287689 | 3546374752298322551 |

Cada hi≤min(L_R,N_R), e as desigualdades r≤R do §3 foram testadas exatamente por `gap_certificate.py`. Assim a faixa [10^12,10^17) está coberta (na realidade até 3×10^18). Os mínimos são resultados computacionais publicados, não recalculados neste projeto. A linha positiva adicional até 10^25 no script não é necessária para a prova.

## 6. Faixa logarítmica (dependência GRH)
Lamzouri, Li e Soundararajan, Corollary 1.1, provam sob GRH de Dirichlet que r<(log p)² para p≥5. Para cada m=17,...,73 e p∈[10^m,10^(m+1)), log 10<7/3 (a soma de Taylor de exp(7/3) até grau 8 excede 10), então r≤floor((7(m+1)/3)²). `final_analytic_certificate.py` verifica exatamente o §3 para todos esses 57 intervalos e todos os k possíveis. Logo [10^17,10^74) está coberto.

Para p≥10^74, escreva L=log p. Temos c≤L^4 (L>148), p≥2(c+1), H≥p/(2c). De fato p≥2(L^4+1) vale no limiar pela comparação racional do script e p/(L^4+1) é crescente para L>4. Se W=2^|Q|, no máximo 53 fatores primos ímpares são menores que 256; para os demais, 2≤q^(1/8). Como Π q divide p−1, W≤2^53 p^(1/8). No limiar p=10^74, p^(3/8)>2^54 L^4: a potência oitava dessa desigualdade, substituindo L por 7·74/3, é verificada exatamente pelo script. O quociente p^(3/8)/L^4 aumenta para L>32/3. Segue para toda a faixa que H≥p/(2L^4)>2^53 p^(5/8)≥W√p. O critério completo do §2, E=Q, aplica-se.

Os §§4–6 particionam todos os primos p>7. A escala t dá os três lados exigidos e o critério de ordem garante ord_p(ab/2)=p−1. QED, como consequência da GRH de Dirichlet e dos resultados computacionais explicitados. O enunciado da GRH necessário foi objeto de formalização anunciada por Alpöge em 20/11/2026, com verificação externa dos cinco teoremas (incluindo os de Dirichlet), de seus enunciados e axiomas. A validade final da aplicação depende da aceitação dessas dependências externas e da revisão desta dedução.

## Referências e reprodução
- Enunciado: https://lefttosolve.com/p/oeis-a260960 ; Wu e Ni: https://arxiv.org/abs/2608.04391 (resultado assintótico).
- R. F. Lukes, C. D. Patterson, H. C. Williams, Some Results on Pseudosquares, Math. Comp. 65 (1996), 361–372, tabelas 4.1–4.2: https://cr.yp.to/bib/1996/lukes.pdf .
- J. P. Sorenson, Sieving for pseudosquares and pseudocubes in parallel using doubly-focused enumeration and wheel datastructures: https://arxiv.org/abs/1001.3316 .
- Y. Lamzouri, X. Li, K. Soundararajan, Conditional bounds for the least quadratic non-residue and related problems, Cor. 1.1: https://arxiv.org/abs/1309.3595 .
- GRH de Dirichlet: verificações externas https://math.mit.edu/~drew/grh/ e https://mrubinst.github.io/grh-lean-verification/ .
- No diretório de pesquisa, execute `python gap_certificate.py`, `python final_analytic_certificate.py`, `g++ -O3 -std=c++17 wheel_gap.cpp -o wheel_gap && ./wheel_gap`, `python verify_wheel.py`. Os programas C++ de enumeração anteriores, verificadores e CSVs estão incluídos. É necessário Python com SymPy e compilador C++17. Não se deve reiniciar o diário AION para reproduzir somente os certificados numéricos. Os cálculos dependentes de resultados bibliográficos não substituem esses resultados por verificação local.
