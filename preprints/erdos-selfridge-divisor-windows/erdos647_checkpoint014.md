# Erdős–Selfridge 647 | Checkpoint 014

## Antecessor primo e divisores suaves

Nota para revisão. Todos os logaritmos são naturais. Seja $S_z(m)$ o produto das potências exatas de primos até $z$ em $m$, com produto vazio igual a 1.

**Proposição.** Para infinitos $n$, escrevendo $L=\log\log n$ e $z=\exp(L^{1/4})$, temos simultaneamente

- $n-1$ primo e $360360\mid n$,
- $\tau(n-2)\ge 2^{L^{3/4}}$,
- $2\tau(S_z(n-k))\le k+2$ para todo $1\le k<n$.

A terceira condição impede que algum divisor com todos os primos até $z$ detecte a falha pelo teste de emparelhamento. O limite usa logaritmo duplo, menor que o do checkpoint 013. A segunda condição garante uma falha real já em $k=2$ para $n$ grande.

### Progressão de primos

Tome $Y$ inteiro grande, $X=\exp(\exp(Y/2))$, $Z=\exp(Y^{1/4})$, $H=\lfloor Y^{0.748}\rfloor$, $M=\mathrm{lcm}(1,\dots,Y)^8$. Seja $P$ o produto de $\lceil Y^{3/4}\rceil$ primos distintos em $(Z,2Z]$, disponíveis pelo teorema dos números primos. Temos $Q=MP\le e^{34Y}$ por Chebyshev ($\log M\le32Y$ para $Y$ grande) e pela estimativa direta para $P$.

Escolha uniformemente um primo $\ell$ em $(X,2X]$ com $\ell\equiv-1\bmod M$, $\ell\equiv1\bmod P$. Esta classe é reduzida. Pelo teorema de Siegel–Walfisz a população é assintótica a $X/(\varphi(Q)\log X)$, pois $e^{CY}=(\log X)^{2C}$ para $C$ fixo. Ponha $n=\ell+1$. Então $L<Y$, $z\le Z$, $M\mid n$ e $P\mid n-2$, provando os dois primeiros itens.

### Crivo condicional

Seja $E$ o evento de nenhum primo $Y<p\le Z$ dividir $n-k$ com $2\le k\le H$. Em cada primo as $H-1$ classes proibidas de $\ell$ são distintas e não nulas. Escreva
$$
V=\prod_{Y<p\le Z}(1-(H-1)/(p-1)),\quad
\mu=\sum_{Y<p\le Z}(H-1)/(p-1)=O(H\log Y).
$$
Por Mertens e pela pequenez dos termos, $V\ge e^{-2\mu}$. Para $b$ suave até $Z$ ponha $g=(b,Q)=(b,M)$ e $w(b)=b/\varphi(b)$. Quando $g\nmid k$ a divisibilidade $b\mid n-k$ é impossível. Nos demais casos a classe combinada tem módulo $[Q,b]$ e, se reduzida, razão de densidades
$$
\varphi(Q)/\varphi([Q,b])\le (g/b)w(b).
$$
Uma classe não reduzida não contribui para os módulos abaixo, menores que $X$.

Para $b\le e^Y$ temos, com $\epsilon=4H/(Y\log Y)$,
$$
\Pr(E)\sim V,\qquad
\Pr(b\mid n-k\ \text{dado }E)\le 2(g/b)w(b)b^\epsilon{\bf1}_{g\mid k}. \tag{1}
$$
De fato retire os primos de $b$ do crivo para majorar a interseção. Trunque Bonferroni em $r,r+1$, com $r$ par assintótico a $Y^{0.749}$. Cada termo para $j$ primos restantes envolve $(H-1)^j$ classes reduzidas, com densidade relativa por classe igual à razão acima dividida pelo produto dos $p-1$ correspondentes. O número total de classes é no máximo $\sum_{j\le r+1}(HZ)^j=e^{o(Y)}$ e os módulos são no máximo $QbZ^{r+1}\le e^{36Y}$. Siegel–Walfisz, com erro absoluto por classe $O(Xe^{-c\sqrt{\log X}})$ para algum $c>0$, dá erro total após normalização $o(e^{-Y}V)$. O erro de truncamento do produto é no máximo $\mu^{r+1}/(r+1)!=o(V)$, pois $r/\mu\to\infty$. A retirada multiplica o produto por no máximo $\exp(4H\log b/(Y\log Y))$. Para $b=1$ nenhuma classe foi retirada e os dois truncamentos dão a equivalência.

Para $b\le X^{1/3}$ suave, Brun–Titchmarsh aplicado até $2X$ ao módulo $[Q,b]\le X^{1/2}$ dá ainda
$$
\Pr(b\mid n-k)\ll (g/b)w(b){\bf1}_{g\mid k}. \tag{2}
$$
Sob $E$, $S_Z(n-k)=k$ para $1\le k\le H$, pois $v_p(M)>v_p(k)$ para $p\le Y$ e $\ell$ é primo maior que $Z$. Basta então $2\tau(k)\le k+2$, contando os divisores próprios até $k/2$.

### Cauda dos divisores

Só precisamos de $k\le D=\exp(10\log X/Y)$. De fato para $m\le 3X$ os primos até $\sqrt{\log X}$ contribuem a $\log\tau(m)$ no máximo $\sqrt{\log X}\log(1+\log(3X)/\log 2)=o(\log X/Y)$. Os maiores têm multiplicidade total até $4\log(3X)/Y$ e cada ocorrência contribui no máximo $\log 2$. Logo $2\tau(m)<D$.

Escreva $\sigma=1/\log Z$. Se $S_Z(n-k)>X^{1/3}$ há divisor suave $X^{1/4}<b\le X^{1/3}$, multiplicando primos até cruzar o primeiro limite. Por (2), somando sobre os múltiplos de $g$ até $D$, a probabilidade para algum $k\le D$ é
$$
\ll D X^{-\sigma/4}\sum_{S_Z(b)=b}w(b)b^{-1+\sigma}
\le D X^{-\sigma/4}Y^{O(1)}=o(V).
$$
O produto de Euler tem logaritmo $O(\log Y)$ por Mertens e $p^\sigma\le e$ para $p\le Z$. Aqui $\sigma=Y^{-1/4}$ domina $1/Y$.

### Momento para todos os deslocamentos restantes

Seja $a=2.1$ e $f$ multiplicativa com $f(p^j)=(j+1)^a-j^a$ para $j\ge1$ e $f(1)=1$. Então $\tau(s)^a=\sum_{b\mid s}f(b)$. Fora da cauda anterior, uma falha para $H<k\le D$ implica que a soma sobre divisores suaves $b\le X^{1/3}$ de $n-k$ excede $(k/2)^a$. Usamos
$$
\sum_{k>H,\ g\mid k} k^{-a}\ll H^{1-a}/g
$$
por comparação integral se $g\le H$ e convergência se $g>H$.

Para $b\le e^Y$ a contribuição à probabilidade condicional de falha por Markov e (1) é no máximo
$$
\ll H^{1-a}\sum_{S_Z(b)=b}f(b)w(b)b^{-1+\epsilon}
\le Y^{0.748(1-a)+(2^a-1)/4+o(1)}=o(1).
$$
De fato $\epsilon\log Z=o(1)$, o termo de grau um em cada fator é $(2^a-1)p^{-1+\epsilon}(1+O(1/p))$ e os graus maiores têm soma limitada uniformemente. Use Mertens e observe que o expoente constante é menor que $-0.001$.

Para $e^Y<b\le X^{1/3}$ usamos (2) e dividimos por $\Pr(E)$. A contribuição é
$$
\ll V^{-1}H^{1-a}e^{-\sigma Y}\sum_{S_Z(b)=b}f(b)w(b)b^{-1+\sigma}
\le V^{-1}H^{1-a}e^{-Y^{3/4}}Y^{O(1)}=o(1).
$$
O produto é limitado como antes, agora com $p^\sigma\le e$, e $H\log Y=o(Y^{3/4})$. Assim a probabilidade condicional de qualquer falha tende a zero. A passagem de $Z$ a $z$ segue por divisibilidade. Isto conclui a prova proposta.

### Escopo e referências

Não se obteve solução do [problema 647](https://www.erdosproblems.com/647). A construção mostra uma limitação de um método específico. O teste direto de $n-2$ elimina todos os exemplos grandes. A prova requer revisão independente.

- [Siegel–Walfisz](https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem)
- [Brun–Titchmarsh](https://en.wikipedia.org/wiki/Brun%E2%80%93Titchmarsh_theorem)
- [Chebyshev e Mertens](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176)
