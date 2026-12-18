# Erdős–Selfridge 647 | Checkpoint 011

## Uma limitação do emparelhamento de divisores

Nota de pesquisa para revisão · 18 de dezembro de 2026

Para $1\le k<n$, escreva $m=n-k$. Se $d\mid m$ e $m>d^2$, os divisores de $d$ e seus complementares em $m$ são disjuntos, donde $\tau(m)\ge 2\tau(d)$. Assim, $2\tau(d)>k+2$ pode certificar uma violação. O resultado abaixo limita a escolha de $d$ nesse argumento.

**Proposição.** Existem infinitos inteiros $n$ com $\tau(n-1)\ge4$ para os quais, simultaneamente para todos os $1\le k<n$ e $d\mid n-k$, vale
$$
2\tau(d)\le k+2
$$
se pelo menos uma das condições seguintes for satisfeita.

1. $d\le\exp((\log n)^{1/4}/4)$.
2. Os primos que dividem $d$ constituem um segmento inicial dos primos, sem restrição aos expoentes.

O segundo caso inclui todos os números altamente compostos. Se faltasse um primo menor que algum primo presente, trocar a potência inteira do maior pela do menor reduziria o número e preservaria a quantidade de divisores, contradizendo a definição de recorde estrito. O enunciado inclui $d=1$.

### 1. Construção

Seja $Y$ inteiro suficientemente grande. Tome
$$
M=\operatorname{lcm}(1,\ldots,Y)^8,\quad
Z=\exp(Y^{1/4}),\quad H=\lfloor Y^{0.748}\rfloor,\quad T=\lfloor e^Y\rfloor.
$$
Escolha um primo $Z<P\le2Z$ por Bertrand (usando a parte inteira de $Z$). Pelo teorema chinês dos restos, há $0\le A<MP$ com $A\equiv0\pmod M$ e $A\equiv1\pmod P$. Ponha $n=A+MPt$, com $T\le t<2T$ inteiro. Então $n-1>P^2$ e $P\mid n-1$, logo $\tau(n-1)\ge4$. Por Chebyshev, ou pela estimativa elementar $\log\operatorname{lcm}(1,\dots,Y)\le4Y$ para $Y$ grande, temos $Y\le\log n\le100Y$. Para a estimativa elementar, ao passar de $u$ a $2u$, a razão dos dois mínimos múltiplos comuns divide $\binom{2u}{u}$ pela fórmula de Legendre. Some em potências de dois até a primeira acima de $Y$. Assim $Z\ge\exp((\log n)^{1/4}/4)$.

Exclua os $t$ para os quais algum primo $Y<p\le Z$ divide algum $n-k$ com $1\le k\le H$. Chame o evento de sobrevivência de $E$, sob a medida uniforme nos $T$ valores de $t$. Em cada primo são proibidas exatamente $H$ classes.

### 2. Controle uniforme do crivo

Escreva $V=\prod_{Y<p\le Z}(1-H/p)$ e $\mu=\sum_{Y<p\le Z}H/p=O(H\log Y)$ por Mertens. Então $V\ge e^{-2\mu}$ para $Y$ grande. Afirmamos que
$$
\Pr(E)=(1+o(1))V,\qquad
\Pr(d\mid n-k\mid E)\le 2\frac{g}{d}\mathbf1_{g\mid k},\quad
g=\gcd(d,M),\quad d\le Z. \tag{1}
$$
Na segunda expressão, trata-se da probabilidade condicional do evento de divisibilidade dado $E$.

Com efeito, se $g\nmid k$, a probabilidade é zero. Caso contrário a condição sobre $t$ é uma classe módulo $d/g$, já que $P>Z$. Para majorar a interseção com $E$, retire do crivo os primos que dividem $d$. Os restantes são coprimos com $d/g$. Para $j$ primos restantes a interseção da classe dada com as condições proibidas nesses primos tem probabilidade
$$
\frac{g}{d}\frac{H^j}{p_1\cdots p_j}+O(H^j/T)
$$
pelo teorema chinês dos restos. Trunque a inclusão-exclusão nos dois índices consecutivos $r,r+1$ com $r$ par e $r\sim Y^{0.749}$. Por Bonferroni, o erro nos produtos independentes é limitado por $(g/d)\mu^{r+1}/(r+1)!$, que é $o((g/d)V)$, pois $r/\mu\to\infty$. Os erros de arredondamento somam no máximo $\sum_{j\le r+1}(HZ)^j/T=\exp(-Y+o(Y))$, também $o((g/d)V)$ uniformemente, pois $d\le Z$ e $0.749+1/4<1$. Com $d=1$ obtemos a primeira afirmação. Remover os primos de $d$ multiplica o produto no máximo por $\exp(2H\log Z/(Y\log Y))=1+o(1)$, provando a segunda.

Para $k\le H$ e $p\le Y$, $v_p(M)>v_p(k)$, logo $v_p(n-k)=v_p(k)$. Assim, sob $E$, todo divisor $d\le Z$ de $n-k$ divide $k$. Como os divisores próprios de $k$ são no máximo $k/2$, temos $2\tau(d)\le2\tau(k)\le k+2$.

### 3. Todos os deslocamentos maiores

Tome $a=21/10$ e a função multiplicativa $f$ dada por $f(1)=1$ e $f(p^j)=(j+1)^a-j^a$ para $j\ge1$. Por telescopagem, $\sum_{b\mid d}f(b)=\tau(d)^a$.

Se para algum $k>H$ existe $d\le Z$ dividindo $n-k$ com $2\tau(d)>k+2$, então $\sum_{b\le Z,\ b\mid n-k} f(b)>(k/2)^a$. Pela união dos eventos, positividade e (1), a probabilidade condicional de alguma dessas falhas é no máximo
$$
2^{a+1}\sum_{b\le Z}\frac{f(b)g_b}{b}
\sum_{k>H,\ g_b\mid k}k^{-a}
\ll H^{1-a}\sum_{b\le Z}\frac{f(b)}b,\qquad g_b=\gcd(b,M).
$$
A soma interna é $O(H^{1-a}/g_b)$ tanto para $g_b\le H$, por comparação integral, quanto para $g_b>H$, pela convergência de $\sum j^{-a}$. Estender a soma a todos os $k>H$ só aumenta o limite.

O produto de Euler majorante tem fatores $1+(2^a-1)/p+O_a(p^{-2})$. Logo, por Mertens, o limite é
$$
O\left(H^{1-a}(\log Z)^{2^a-1}\right)
=O\left(Y^{(2^{2.1}-1)/4-0.748\cdot1.1}\right)=o(1).
$$
O expoente é aproximadamente $-0.00102654$. A negatividade também segue de $1.072^{10}>2$, que implica $2^{2.1}<4.288$. Como $\Pr(E)>0$, para todo $Y$ suficientemente grande existe um sobrevivente que satisfaz o primeiro caso da proposição.

### 4. Divisores de suporte inicial sem limite de tamanho

Fixe qualquer $n$ da progressão e $d\mid n-k$, e ponha $g=\gcd(d,M)$. Sempre $g\mid k$.

Se todos os primos de $d$ são no máximo $Y$, seja $r$ o número daqueles cujo expoente em $d$ excede o de $M$. Para $r=0$, $d\mid k$ basta. Para $r\ge1$, cada um desses primos contribui para $g$ com uma potência $p^{8\lfloor\log_pY\rfloor}\ge Y^4$. Portanto $g\ge Y^{4r}$. Como $\log n\le100Y$, cada expoente adicional multiplica a contagem de divisores por no máximo $CY$ por primo, com $C$ absoluto. Logo
$$
2\tau(d)\le2\tau(g)(CY)^r\le4\sqrt g(CY)^r\le g\le k
$$
para $Y$ grande.

Se o suporte é inicial e inclui algum primo acima de $Y$, então $g\ge\prod_{p\le Y}p\ge e^{cY}$ por Chebyshev, com $c>0$. Já $\tau(d)\ll_\varepsilon d^\varepsilon$ para todo $\varepsilon>0$. De fato, nos primos $p\ge2^{1/\varepsilon}$ vale $j+1\le2^j\le p^{\varepsilon j}$, e nos demais o supremo de $(j+1)/p^{\varepsilon j}$ é finito para cada primo. Escolha $100\varepsilon<c$. Obtemos $2\tau(d)\le g\le k$ para $Y$ grande. Isso conclui a prova. $\square$

### Exemplo finito e código de conferência

O exemplo ilustra o mecanismo. Ele não é usado na prova assintótica. O código usa Python 3 e SymPy.

~~~python
from sympy import primerange, factorint
from math import prod
n=107002055160
assert factorint(n-1)=={22643:1,4725613:1}
t=[0]*14919
for a in range(1,len(t)):
    for b in range(a,len(t),a):
        t[b]+=1
def hit(d,v):
    k=1+(n-1)%d
    return 2*v>k+2
assert next(d for d in range(1,len(t)) if hit(d,t[d]))==14918
assert (n-1)%14918+1==2 and n-2>14918**2
P=list(primerange(2,100))
assert prod(P)>n
def check(d,i,cap,v):
    assert not hit(d,v)
    count=1
    for a in range(1,cap+1):
        d*=P[i]
        if d>=n:
            break
        count+=check(d,i+1,a,v*(a+1))
    return count
assert check(1,0,n.bit_length(),1)==2990
~~~

Para cada divisor testado, o menor deslocamento positivo congruente a $n$ módulo $d$ é $1+(n-1)\bmod d$. Se ele falha no teste de emparelhamento, nenhum deslocamento maior para esse mesmo divisor o satisfaz. A enumeração percorre os suportes iniciais de expoentes não crescentes, classe que contém todos os recordistas de divisores por troca de primos. A proposição assintótica cobre ainda os expoentes não ordenados.

### Fontes e escopo

- [Enunciado e progresso no problema 647](https://aixiv.online/problems/erdos-647).
- [Chebyshev e Mertens, notas da ETH Zürich, proposição C.3.1](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176).
- [Postulado de Bertrand](https://mathworld.wolfram.com/BertrandsPostulate.html).

A conclusão diz respeito ao teste por emparelhamento. Não exclui outros usos dos números altamente compostos, nem prova ou refuta a conjectura de Erdős–Selfridge. A originalidade e a prova ainda requerem revisão externa.
