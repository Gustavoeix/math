# Erdős–Selfridge 647 | Checkpoint 010
## Uma lista esparsa de deslocamentos para a certificação do excesso de divisores

Nota de pesquisa para revisão · 18 de dezembro de 2026

### Enunciado

Seja $M(X)=\max_{1\le m\le X}\tau(m)$, onde $\tau$ conta os divisores positivos. Para todo $X$ suficientemente grande existe uma lista $K_X\subseteq[1,M(X)]\cap\mathbb N$ com
$$
|K_X|\ll M(X)(\log X)^{-1/25}
$$
tal que, simultaneamente para todo inteiro $2\le n\le X$, vale a equivalência
$$
\forall\,1\le k<n,\quad\tau(n-k)\le k+2
\quad\Longleftrightarrow\quad
\forall\, k\in K_X,\ k<n,\quad\tau(n-k)\le k+2.
$$

A lista é definida sem conhecer $n$. O resultado é assintótico e não fornece por si só uma estimativa prática para o custo de gerar a lista. Ele não decide se há solução com $n>24$. A prova é proposta para revisão, sem reivindicação de prioridade.

### 1. Parâmetros e troca de fatores

Todos os logaritmos são naturais, salvo indicação em contrário. Ponha
$$
L=\log X,\quad y=L^{3/10},\quad R=\log y,\quad
H=\lfloor R^{3/2}\rfloor,\quad B=\lfloor R^{13/20}\rfloor.
$$
Usaremos apenas os primos $H<p\le y$. Para cada um, defina
$$
a_p=\left\lfloor\frac{(9/10)\log L}{\log p}\right\rfloor,
\qquad w_p=\frac{2}{a_p+1}.
$$
Temos $a_p\ge3$ e $p^{a_p}\le L^{9/10}$. Se $m\le X$ tem pelo menos $\lfloor y\rfloor$ fatores primos distintos maiores que $L^{9/10}$, então
$$
\tau(m)\le M(X)\prod_{H<p\le y,\ p\nmid m} w_p. \tag{1}
$$
De fato, associe a cada primo ausente um primo grande distinto $q$ de $m$. Substitua a potência exata $q^e$ por $p^{ea_p}$. O inteiro não cresce e a razão entre os números de divisores é pelo menos $(a_p+1)/2$, pois $(ea_p+1)/(e+1)\ge(a_p+1)/2$. As trocas não interferem umas nas outras.

Nos demais casos o número de primos distintos é no máximo $L^{9/10}+y$ e todo expoente é no máximo $L/\log 2$. Assim, $\tau(m)\le U=(1+L/\log 2)^{L^{9/10}+y}$. Por outro lado, o produto dos primeiros $\lfloor L^{19/20}\rfloor$ primos é menor que $X$ para $X$ grande, pela estimativa de Chebyshev para a contagem de primos. Logo $M(X)\ge 2^{\lfloor L^{19/20}\rfloor}$. Segue que $U=o(M(X)L^{-A})$ para todo $A>0$ fixo.

### 2. Definição da lista por uma probabilidade finita

Inclua inicialmente todos os deslocamentos positivos até $\lceil U\rceil+H$. Considere uma possível falha posterior em $k<n$, com $m=n-k$ e todos os testes até $H$ satisfeitos.

Ponha $D=\operatorname{lcm}(1,\ldots,B)$. Para cada resíduo $b\bmod D$, defina
$$
T_s(b)=\sum_{d\le B}\mathbf1_{s\equiv b\pmod d},\qquad 1\le s\le H.
$$
Retenha, independentemente, cada primo $H<p\le y$ com probabilidade $1-w_p$. Para um inteiro $k$, seja $Z_s$ o número de primos retidos que dividem $k-s$. Escreva
$$
W_b(k)=\Pr\big(T_s(b)2^{Z_s}\le s+2\text{ para todo }1\le s\le H\big).
$$
Se $b\equiv n\pmod D$ e nenhum primo ausente de $m$ for retido, todos os primos contados em $Z_s$ dividem $n-s$. Os $T_s(b)$ divisores pequenos podem ser multiplicados pelos produtos de quaisquer subconjuntos desses primos, gerando divisores distintos, pois $B<H<p$. Portanto
$$
W_b(k)\ge\prod_{H<p\le y,\ p\nmid m}w_p.
$$
Por (1), uma falha implica $k<M(X)W_b(k)$. Acrescente à lista todo $1\le k\le M(X)$ que satisfaça essa última desigualdade para algum $b$. Não há hipótese probabilística sobre a fatoração de $m$.

Cada $W_b$ tem período $Q=\prod_{H<p\le y}p$. Em cada classe $r\bmod Q$ há no máximo $M(X)W_b(r)/Q+1$ valores positivos abaixo do limiar. Assim
$$
|K_X|\le\lceil U\rceil+H+D Q+D M(X)\max_b\mathbb E_{k\bmod Q} W_b(k). \tag{2}
$$
Aqui $\log D\le B\log B=o(R)$ e $\log Q\le y\log y$. Em particular, $DQ=o(M(X)L^{-A})$ para todo $A$ fixo.

### 3. Desacoplamento exato

Ao tomar $k$ uniforme módulo $Q$, pelo teorema chinês dos restos as escolhas para primos diferentes são independentes. Um primo $p$ contribui a no máximo uma posição $s$, pois $p>H$. Sua probabilidade de contribuir a uma posição específica é $u_p=(1-w_p)/p$.

Substitua, um primo de cada vez, a escolha de no máximo uma posição por $H$ escolhas de Bernoulli independentes, todas com probabilidade $u_p$. Fixe as escolhas dos demais primos. Se algum limite já foi excedido, a probabilidade de sucesso permanece zero. Caso contrário, seja $J$ o conjunto de posições onde um acréscimo unitário causaria falha. A probabilidade de sucesso passa de $1-|J|u_p$ para $(1-u_p)^{|J|}$, que é maior ou igual. Repetindo para todos os primos e escrevendo $Z$ para uma soma de Bernoullis independentes de parâmetros $u_p$, segue
$$
\mathbb E W_b(k)\le\prod_{s=1}^H\Pr(T_s(b)2^Z\le s+2)
\le \exp\left(-\sum_{s=1}^H\Pr(T_s(b)2^Z>s+2)\right). \tag{3}
$$

### 4. Estimativa das probabilidades marginais

Seja $\lambda=\sum u_p$. Por Mertens,
$$
\log(R/\log H)-2/3+o(1)\le\lambda\le\log(R/\log H)+o(1).
$$
Com efeito, $\sum_{H<p\le y}1/p=\log\log y-\log\log H+o(1)$, por soma parcial aplicada a $\sum_{p\le x}(\log p)/p=\log x+O(1)$. Além disso, $w_p\le2\log p/((9/10)\log L)$, de modo que a perda é no máximo $2/3+o(1)$. Em particular $\lambda\sim\log R$.

Para $j\le3\lambda$ inteiro não negativo, uniformemente,
$$
\Pr(Z=j)\ge(1-o(1))e^{-\lambda}\frac{\lambda^j}{j!}
=(1-o(1))e^\lambda 2^{-j}\Pr(V=j),\qquad V\sim\mathrm{Poisson}(2\lambda). \tag{4}
$$
De fato, $\prod(1-u_p)=e^{-\lambda+O(1/H)}$ pois $\sum u_p^2\le\sum_{i>H}i^{-2}=O(1/H)$. Na expansão para exatamente $j$ sucessos, substitua $u_p/(1-u_p)$ por $u_p$ para obter um limite inferior. A soma dos produtos sobre subconjuntos de tamanho $j$ é $\lambda^j/j!$ vezes a probabilidade de não haver repetição em $j$ sorteios independentes com pesos $u_p/\lambda$. A probabilidade de colisão é $O(j^2/(H\lambda^2))=o(1)$.

### 5. A contribuição dos divisores pequenos

Considere todos os inteiros $r$ com $|r-2\lambda|\le\lambda^{3/5}$. Nos blocos $I_r=[2^r,2^{r+1})\cap\mathbb N$, ponha $N=2^r$. Uniformemente, $N=R^{2\log2+o(1)}$, logo $B=o(N)$ e $2N\le H$ para $R$ grande. Suprimindo $b$ da notação,
$$
\sum_{s\in I_r}T_s=N\log B+O(N+B).
$$
Também
$$
\sum_{s\in I_r}T_s^2
\le N\sum_{d,e\le B}\frac1{\operatorname{lcm}(d,e)}+B^2
\ll N(\log B)^3+B^2.
$$
A última estimativa segue escrevendo $d=ga$, $e=gb$, com $g=\gcd(d,e)$, e majorando a soma de $1/(gab)$ por três somas harmônicas. Aqui $B^2=o(N)$, pois $13/10<2\log 2$. Descartar os $s$ com $T_s>(\log B)^4$ custa $O(N/\log B)$ na primeira soma. Nos demais termos ainda temos massa $(1-o(1))N\log B$.

Para esses $s$ tome
$$
j_s=\left\lfloor\log_2\left(\frac{s+2}{T_s}\right)\right\rfloor+1.
$$
Então $T_s2^{j_s}>s+2$, $2^{-j_s}\ge T_s/(2(s+2))$ e $j_s=r+O(\log\lambda)$. Pelas razões consecutivas $\Pr(V=i+1)/\Pr(V=i)=2\lambda/(i+1)$, temos uniformemente $\Pr(V=j_s)=(1+o(1))\Pr(V=r)$, pois $\lambda^{-2/5}\log\lambda=o(1)$.

Some (4) para $j=j_s+h$, com $0\le h\le\lfloor\log\lambda\rfloor$. A mesma comparação das massas de Poisson vale em toda essa faixa. A soma dos pesos $2^{-h}$ tende a 2. Portanto
$$
\Pr(T_s2^Z>s+2)\ge(1-o(1))e^\lambda\frac{T_s}{s+2}\Pr(V=r).
$$
Para obter a constante, mantemos o peso $1/(s+2)$. Para cada $d\le B$, a contagem na classe $b\bmod d$ tem erro de no máximo 1 em todo prefixo do bloco. Somando por partes contra o peso decrescente, obtemos
$$
\sum_{s\in I_r,\ s\equiv b\bmod d}\frac1{s+2}=\frac{\log 2}{d}+O(1/N).
$$
Somando sobre $d\le B$ e subtraindo o descarte já limitado por $O(1/\log B)$ com esse peso, obtemos $(\log2+o(1))\log B$. Segue
$$
\sum_{s\in I_r}\Pr(T_s2^Z>s+2)
\ge (1-o(1))(\log 2)e^\lambda\log B\Pr(V=r).
$$
A massa dos $r$ considerados tende a 1 por Chebyshev, pois a variância de $V$ é $2\lambda$. Logo, uniformemente em $b$,
$$
\sum_{s\le H}\Pr(T_s2^Z>s+2)
\ge (1-o(1))(\log 2)e^\lambda\log B
\ge \left(\frac{13(\log 2)e^{-2/3}}{100}-o(1)\right)\log L.
$$
Com efeito, $e^\lambda\ge(e^{-2/3}-o(1))R/\log H$, $\log B/\log H\to13/30$ e $R=(3/10)\log L$. Como $13(\log 2)e^{-2/3}/100\approx0,046263>1/25$, as relações (2) e (3), com $D=L^{o(1)}$, provam o limite anunciado. A implicação recíproca do enunciado é imediata por inclusão. $\square$

### Escopo e referências

A construção usa somente estimativas clássicas para primos e contagem finita. Não exige a conjectura de Dickson. Não afirma que a lista contenha uma violação para cada $n>24$. O parâmetro $X$ precisa ser suficientemente grande, sem limiar numérico certificado. O cálculo de todas as probabilidades por enumeração direta pode custar mais que examinar a janela original.

- [Problema de Erdős e Selfridge 647](https://www.erdosproblems.com/647).
- [ETH Zürich, Probabilistic Number Theory, proposição C.3.1](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176). Estimativas de Chebyshev e Mertens.
- [Yi Yu, limites de densidade para o problema 647](https://aixiv.online/abs/2612.01337). Contexto bibliográfico. O objeto contado aqui é o conjunto de deslocamentos, e não a quantidade de inteiros com excesso pequeno.
