# Erdős–Selfridge 647 | Checkpoint 013

## Limitação dos certificados por divisores suaves

Nota para revisão. Escreva $\tau$ para o número de divisores positivos, $S_z(x)$ para o maior divisor de $x$ com todos os primos até $z$ e $R_z(x)=x/S_z(x)$. Se $d\mid n-k$ e $d^2<n-k$, emparelhar os divisores de $d$ com os complementares dá $\tau(n-k)\ge2\tau(d)$.

**Proposição.** Há infinitos $n$ com $\tau(n-1)\ge4$ para os quais, com $z=\exp((\log n)^{1/4}/4)$, simultaneamente para todo $1\le k<n$,
$$
2\tau(S_z(n-k))\le k+2.
$$
Portanto nenhum divisor suave certifica a violação pelo emparelhamento, mesmo sem limitar o tamanho do divisor. No checkpoint 011 o limite de tamanho só era dispensado para suportes iniciais ou primos muito pequenos.

### Construção e crivo

Para inteiro $Y$ grande, tome
$$
M=\mathrm{lcm}(1,\dots,Y)^8,\quad Z=e^{Y^{1/4}},\quad
H=\lfloor Y^{0.748}\rfloor,\quad K=e^{Y^{0.749}},\quad T=\lfloor e^Y\rfloor.
$$
Escolha por Bertrand um primo $Z<P\le2Z$ e por restos chineses $0\le A<MP$ com $M\mid A$ e $P\mid A-1$. Ponha $n=A+MPt$, com $t$ uniforme nos inteiros de $[T,2T)$. Temos $Y\le\log n\le100Y$ pela estimativa de Chebyshev para $\log\mathrm{lcm}(1,\dots,Y)$ (basta o limite $4Y$). Assim $z\le Z$ e $P^2<n-1$, o que garante a violação em $k=1$.

Seja $E$ o evento em que nenhum primo $Y<p\le Z$ divide algum $n-k$ para $1\le k\le H$. Escreva $V=\prod_{Y<p\le Z}(1-H/p)$ e $\mu=\sum_{Y<p\le Z}H/p=O(H\log Y)$ por Mertens. Para $b\le e^{Y/3}$ suave até $Z$, ponha $g=(b,M)$ e $\epsilon=2H/(Y\log Y)$. Então
$$
\Pr(E)\sim V\ge e^{-2\mu},\qquad
\Pr(b\mid n-k\ \text{dado }E)\le 2\,g b^{-1+\epsilon}{\bf1}_{g\mid k}. \tag{1}
$$
De fato, a divisibilidade é impossível se $g\nmid k$ e de outro modo exige uma classe módulo $b/g$, pois $P\nmid b$. Remova do crivo os primos de $b$. Nos primos restantes cada interseção de $j$ restrições proibidas com a classe tem probabilidade $(g/b)H^j/(p_1\cdots p_j)+O(H^j/T)$ pelos restos chineses. Trunque Bonferroni em $r,r+1$, com $r$ par assintótico a $Y^{0.749}$. O erro do produto independente é no máximo $(g/b)\mu^{r+1}/(r+1)!=o((g/b)V)$, pois $r/\mu\to\infty$. Os arredondamentos custam $\sum_{j\le r+1}(HZ)^j/T=\exp(-Y+o(Y))=o((g/b)V)$. Para $b=1$ isso prova a primeira estimativa. A remoção aumenta o produto por fator no máximo $\exp(2H\log b/(Y\log Y))$, dando (1).

Sob $E$, para $k\le H$ temos $S_Z(n-k)=k$ porque $v_p(M)>v_p(k)$ para $p\le Y$. Logo basta $2\tau(k)\le k+2$, que segue contando os divisores próprios até $k/2$.

### Deslocamentos intermediários

Primeiro excluímos $S_Z(n-k)>e^{Y/3}$ para algum $k\le K$. Nesse caso, multiplicando os fatores primos com repetição até cruzar $e^{Y/4}$, obtemos divisor suave $e^{Y/4}<b\le e^{Y/3}$. Sem condicionar, sua probabilidade para cada $k$ é no máximo $2g/b$ se $g\mid k$, e zero caso contrário. Somando primeiro sobre $k$ e usando $\sigma=1/\log Z$ obtemos o limite
$$
2K\sum_{b>e^{Y/4},\ S_Z(b)=b}1/b
\le 2K e^{-\sigma Y/4}\prod_{p\le Z}(1-p^{-1+\sigma})^{-1}
=\exp(-Y^{3/4}/4+o(Y^{3/4})).
$$
Aqui $p^\sigma\le e$ e Mertens limita o logaritmo do produto por $O(\log Y)$. Esse erro é $o(V)$.

Mostraremos até que, para $H<k\le K$,
$$
2\tau(S_Z(n-k))\le\sqrt{kH}.
$$
Ponha $a=2.1$ e defina a função multiplicativa $f_a(p^j)=(j+1)^a-j^a$ para $j\ge1$, $f_a(1)=1$. Então $\tau(s)^a=\sum_{b\mid s}f_a(b)$. Fora da exceção anterior basta somar sobre $b\le e^{Y/3}$ suaves. Por (1), a probabilidade condicional de falha fora dessa exceção é no máximo
$$
2^{a+1}H^{-a/2}\sum_b f_a(b)g b^{-1+\epsilon}
\sum_{k>H,\ g\mid k} k^{-a/2}
\ll H^{1-a}\prod_{p\le Z}\left(1+\sum_{j\ge1} f_a(p^j)p^{-j(1-\epsilon)}\right).
$$
A soma interna é $O(H^{1-a/2}/g)$ por comparação integral para $g\le H$ e convergência para $g>H$. Como $\epsilon\log Z=o(1)$, os termos de grau um no logaritmo do produto somam no máximo $(2^a-1+o(1))\log\log Z+O(1)$ por Mertens. Os demais graus têm soma limitada pois $\epsilon<1/4$ eventualmente. O limite é $Y^{(2^a-1)/4-0.748(a-1)+o(1)}=o(1)$, com expoente constante inferior a $-0.001$.

### Grandes deslocamentos

Para $k>K$ controlamos diretamente $\tau(n-k)$. Todo $1\le x\le e^{100Y}$ admite
$$
\tau(x)^2\le 2^{2400}\sum_{b\mid x,\ b\le e^{Y/3}}\tau(b)^{2400}.
$$
De fato, há no máximo 600 fatores primos acima de $e^{Y/6}$ com multiplicidade. Agrupe os demais sucessivamente até atingir $e^{Y/6}$ em cada bloco, deixando um eventual resto menor. Cada bloco é no máximo $e^{Y/3}$ e há no máximo 601 blocos. Pela submultiplicatividade de $\tau$, basta tomar o bloco com maior contagem de divisores, ou 1 se não houver blocos.

Agora use $g=(b,MP)$, pois $b$ pode conter $P$. Para cada $k$, a probabilidade incondicional de $b\mid n-k$ é no máximo $2g{\bf1}_{g\mid k}/b$. A probabilidade de algum $K<k<n$ com $2\tau(n-k)>k$ fica limitada por
$$
C\sum_{b\le e^{Y/3}}\frac{\tau(b)^{2400}g}{b}\sum_{k>K,\ g\mid k}k^{-2}
\ll K^{-1}\sum_{b\le e^{Y/3}}\frac{\tau(b)^{2400}}b
\ll K^{-1}Y^{2^{2400}-1}=o(V).
$$
A última estimativa vem do produto de Euler majorante com fatores $1+2^{2400}/p+O(p^{-2})$ e Mertens. As constantes são fixas e enormes. Como $\log K=Y^{0.749}$ domina $H\log Y$, o limite vale assintoticamente.

Logo, condicionalmente a $E$, a probabilidade de sucesso tende a um. A monotonicidade por divisibilidade permite trocar $Z$ por $z$. Isso prova a proposição.

**Consequência adicional.** Para os mesmos inteiros, se $H<k\le K$ e $d\mid n-k$ satisfaz $2\tau(d)>k+2$, então $\tau(R_z(d))>\sqrt{k/H}$ por multiplicatividade. Para $k>K$ não há tal divisor. A construção força $n-1$ composto, de modo que não resolve o caso em que $n-1$ é primo. A prova é uma proposta para revisão, sem alegação de prioridade ou certificação formal.

Referências de base: [problema 647](https://www.erdosproblems.com/647), [Chebyshev e Mertens](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176), [Bertrand](https://mathworld.wolfram.com/BertrandsPostulate.html).
