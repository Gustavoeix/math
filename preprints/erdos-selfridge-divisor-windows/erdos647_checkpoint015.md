# Erdős–Selfridge 647 | Checkpoint 015

## Uma janela curta em intervalos de posição arbitrária

Proposta de demonstração para revisão independente. Todos os logaritmos são naturais, salvo indicação contrária. Sejam $L=\log X$, $u=\log L$, $T=\sqrt{L/u}$.

**Proposição.** Fixe $0<a<\log 2<b<1$. Em qualquer intervalo de $X$ inteiros consecutivos maiores que $L^b$, no máximo
$$
X\exp(-cT)
$$
inteiros $n$ satisfazem $\tau(n-k)\le 2k$ para todo inteiro $L^a\le k\le L^b$, para $X$ suficientemente grande e alguma constante $c>0$. Em particular esse limite vale para os sobreviventes do problema 647, inclusive com as condições de primalidade dos dois primeiros deslocamentos. O denominador é o tamanho do intervalo inteiro.

### 1. Modelo independente após fixar os primos pequenos

Ponha $H=\lfloor L^b\rfloor$, $Q=\prod_{p\le H}p$, $Z=\exp(\eta T)$ com $\eta=10^{-6}$. Fixe $n$ módulo $Q$. A classe no intervalo tem $N=X/Q+O(1)=X^{1-o(1)}$ elementos, pois $\log Q\le H\log H=o(L)$. Para $k$ na janela, ponha
$$
s_k=\min(\lfloor\sqrt u\rfloor,\#\{p\le H:p\mid n-k\}).
$$
No modelo, para cada primo $H<p\le Z$ sorteie independentemente uma classe uniforme módulo $p$. Um acerto em $k$ ocorre se a classe é $k\bmod p$. Seja $W_k$ o número de acertos. Cada primo acerta no máximo um índice. Nos inteiros use a classe efetiva de $n$ em vez do sorteio. O evento $A_k$ dado por $2^{s_k+W_k}>2k$ certifica uma falha, pois fatores primos distintos fornecem ao menos esse número de divisores.

### 2. Quantidade esperada de falhas

No modelo, a lei marginal $W$ é soma de Bernoullis com média, por Mertens,
$$
\lambda=\sum_{H<p\le Z}1/p=\log(\eta T)-\log\log H+o(1)=u/2+O(\log u).
$$
Temos $\mathbb E 2^W=\prod(1+1/p)\asymp e^\lambda\asymp\eta T/u$. Ao ponderar a lei por $2^W/\mathbb E2^W$, as probabilidades passam a $2/(p+1)$. A nova massa em cada inteiro $j$ com $|j-2\lambda|\le 4\sqrt u$ é $\gg1/\sqrt u$. De fato a distância de variação à Poisson de média $\sum 2/(p+1)=2\lambda+O(1/H)$ é $O(\sum_{p>H}p^{-2})=O(1/H)$, somando as distâncias individuais entre Bernoulli e Poisson de mesma média, que são quadráticas no parâmetro. A estimativa segue de Stirling. Portanto
$$
\Pr(W=j)\gg (\eta T/u)2^{-j}/\sqrt u.
$$

Para cada inteiro $i$ com $|i-2\lambda|\le\sqrt u$, o bloco $2^i\le k<2^{i+1}$ está na janela, pois $i\log 2=(\log 2+o(1))u$. Nele,
$$
\sum_k 2^{s_k}\gg 2^i u. \tag{1}
$$
Para provar isto, tome $D=\lfloor L^{a/2}\rfloor$. Some sobre $d\le D$ livres de quadrados os índices $k\equiv n\bmod d$. A soma é $\gg 2^i\log D$ pela série harmônica dos livres de quadrados (a proporção excluída por quadrados é no máximo $\sum_{m\ge2}m^{-2}<1$). Ponha $B=D$. Descarte os índices com mais de $\lfloor\sqrt u\rfloor$ primos distintos até $B$ em $n-k$. Para cada $d$, a soma dessa contagem de primos na progressão é no máximo
$$
(2^i/d+1)\omega(d)+\sum_{p\le B,\ p\nmid d}(2^i/(dp)+1).
$$
A contagem restrita truncada é no máximo $s_k$. Somando o limite e usando $\sum_{d\le D}\omega(d)/d\ll\log D\log\log D$ por soma sobre primos, obtemos $O(2^i u\log u+DB)$, com $DB\le L^a=o(2^i)$. Dividir por $\lfloor\sqrt u\rfloor$ dá perda $o(2^i u)$. Nos índices retidos o número de divisores contados não excede $2^{s_k}$. Isto prova (1).

Tome $j=i+2-s_k$, suficiente para $A_k$. A estimativa local e (1) dão soma de probabilidades $\gg\eta T/\sqrt u$ por bloco. Somando os blocos, $\sum_k\Pr(A_k)\gg\eta T$. Selecione deterministicamente um subconjunto de índices com soma $m$ entre $c_0 T$ e $c_0T+1$, com $0<c_0<1/100$ suficientemente pequeno. A seleção depende apenas da classe módulo $Q$.

### 3. Controle no modelo

Para eventos em índices distintos, a probabilidade de interseção dos $A_k$ é no máximo o produto das probabilidades, e o mesmo vale para seus complementos. Com efeito, para um primo, funções crescentes de dois grupos disjuntos de indicadores de acerto têm covariância não positiva. Subtraindo de cada função seu valor na origem, sobram funções não negativas cujo produto é zero. A propriedade persiste ao juntar vetores independentes, condicionando no primeiro e aplicando a propriedade às esperanças condicionais, ainda crescentes. Para funções decrescentes basta trocar os sinais. Indução no número de eventos conclui o argumento.

Logo a probabilidade de nenhuma falha selecionada é no máximo $e^{-m}$. A soma das interseções de ordem $r$ é no máximo $m^r/r!$. Trunque a inclusão-exclusão para nenhuma falha no menor inteiro par $r\ge T$. Pelo limite de Bonferroni de ordem $r-1$, o truncamento superior no modelo é no máximo $e^{-m}+m^r/r!\le e^{-m}+e^{-2T}$ para $X$ grande.

### 4. Transferência uniforme para os inteiros

Fixe um conjunto de $h\le r$ índices selecionados. Registre apenas os acertos nesses índices, como pares $(p,k)$. Um padrão exigindo $j$ acertos com primos distintos tem probabilidade nos inteiros igual a $\prod 1/p+O(1/N)$ pelos restos chineses. Padrões incompatíveis têm massa zero nos dois espaços.

Seja $J=\lceil100Tu\rceil$. Para qualquer função indicadora $f$ do conjunto de acertos, use o polinômio truncado
$$
P(B)=\sum_{C\subseteq B,\ |C|\le J}\sum_{D'\subseteq C}(-1)^{|C|-|D'|}f(D').
$$
Para $|B|\le J$ ele é exato por inversão. Para $|B|>J$, o erro é no máximo $2\cdot 3^J\binom{|B|}{J}$, usando $\binom{|B|}{j}\le\binom{|B|}{J}\binom Jj$. No modelo a esperança do binomial é no máximo $(h\lambda)^J/J!$ por independência entre primos. Nos inteiros acrescenta-se no máximo $(hZ)^J/N$. A diferença das esperanças de $P$ é no máximo $(J+1)(2hZ)^J/N$ para $h\ge1$. Esses termos de arredondamento, mesmo multiplicados por $3^J$, são $O(e^{-L/2})$, pois $J\log Z=(100\eta+o(1))L$ e $J\log(6r)=o(L)$. Como $h\lambda\le 2Tu$ eventualmente, o erro total por interseção é menor que $e^{-100Tu}$ para $X$ grande, por $J!\ge(J/e)^J$.

Aplique a estimativa à indicadora de interseção dos $h$ eventos. Há no máximo $(r+1)H^r\le e^{3Tu}$ termos no truncamento exterior. Assim a probabilidade real de nenhuma falha é no máximo $e^{-m}+e^{-2T}+e^{-90Tu}$. Somar sobre as classes módulo $Q$ prova a proposição.

### Alcance

O argumento usa apenas uma faixa móvel de deslocamentos e vale uniformemente na origem do intervalo. Não prova inexistência de soluções isoladas. O preprint de [Yi Yu](https://aixiv.online/abs/2612.01337) já enuncia limites de densidade com expoente positivo para uma faixa ampla de limiares. O resumo foi consultado, sem comparação integral das provas nem reivindicação de prioridade. Referência para a soma sobre primos em [Mertens](https://metaphor.ethz.ch/x/2021/fs/401-3109-65L/probabilistic-number-theory-fs-2021.pdf#page=176).
