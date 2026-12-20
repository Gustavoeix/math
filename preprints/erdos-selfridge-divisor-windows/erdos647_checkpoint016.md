# Erdős–Selfridge 647 | Checkpoint 016, encerramento

Uma solução é um inteiro $n>24$ com $\tau(n-k)\le k+2$ para $1\le k<n$. Usamos a redução $360360\mid n$ do [C-150](https://cairn-commons.com/claims/C-150). Para $n>360360^2+24$ o arquivo verify_647.py também verifica os passos dessa redução. Se $M\mid n$ e $n\equiv rM\bmod pM$, então $d=\gcd(rM-k,pM)$ divide $n-k$. Para cada resíduo não nulo de cada passo o código encontra $k$ com $2\tau(d)>k+2$. Como $d^2<n-k$, os divisores de $d$ e seus complementares em $n-k$ são disjuntos. Assim $pM\mid n$ por indução. Os casos menores estão na faixa excluída em C-150.

## Distâncias e progressões

Ponha $S=\{1,2,3,4,5,6,8,9,10,12,18,20,24\}$. Cada $k\in S$ divide 360360 e satisfaz $4\tau(k)>k+2$. Para um primo $p\ge17$ e $n>(24p)^2+24$, uma solução não pode satisfazer $n\equiv k\bmod p$ para nenhum $k\in S$. De fato $kp\mid n-k$, $(kp)^2<n-k$ e $2\tau(kp)=4\tau(k)$, uma contradição.

Para $p=17$ restam $R=\{0,11,13,14,15,16\}$. Como $R-R$ módulo 17 omite exatamente $7,8,9,10$, duas soluções não podem ter distância em nenhuma dessas quatro classes. A enumeração está em verificar_016.py.

Se $n,n+d,\ldots,n+(r-1)d$ são soluções, $d>0$, para cada primo $p\ge17$ com $n>(24p)^2+24$ e $r>p-|S\bmod p|$ temos $p\mid d$. Caso contrário os primeiros $\min(r,p)$ termos ocupam resíduos distintos, em número superior ao permitido. Em particular, se $r\ge11$ e $n>(24(r+12))^2+24$, segue
$$
360360\prod_{17\le p\le r+12,\ p\ {\rm primo}} p\mid d.
$$
Para $p=17,19,23$ restam respectivamente 6, 8 e 11 resíduos. Para $r=11$ o primo 23 exige cuidado, pois a contagem sozinha permite 11 termos. Nesse caso, ocupar os 11 resíduos exigiria que o conjunto restante fosse uma progressão módulo 23. O teste explícito em verificar_016.py exclui essa possibilidade. Para $p>23$, os 13 resíduos proibidos são distintos.

O resultado restringe pares e progressões. Não exclui soluções isoladas. Problema em aberto nesta investigação.
