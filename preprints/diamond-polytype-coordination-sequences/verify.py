"""Python 3. Verificação por busca em largura das esferas da rede tetraédrica.
Execute python arithmos_polytypes.py ou python arithmos_polytypes.py ++- 0 1 20
Argumentos: período de sinais, bicamada k, orientação u, raio máximo.
+ indica A->B->C->A e - indica o sentido inverso. u=1 é o átomo superior.
"""
import sys
from itertools import product
from fractions import Fraction

def signs(word):
    if not word or set(word)-set('+-'):
        raise ValueError("Use apenas + e -")
    return tuple(1 if c=='+' else -1 for c in word)

def shell(s,k,u,n):
    if u not in (0,1) or n<0 or not s:
        raise ValueError("Parâmetros inválidos")
    if n==0:
        return 1
    m,r=divmod(n,2)
    def total(j,start,step):
        q,b=divmod(j,len(s))
        return q*sum(s)+sum(s[(start+i*step)%len(s)] for i in range(b))
    a=total(m+r*u,k,1)
    b=total(m+r*(1-u),k-1,-1)
    num=21*n*n+16-3*r-2*(a*a+b*b)
    assert num%8==0
    return num//8

def bfs(s,k,u,R):
    seen=front={(k,0,0,u)}
    for n in range(R+1):
        yield len(front)
        if n==R:
            break
        nxt=set()
        for j,x,y,v in front:
            nxt.add((j,x,y,1-v))
            d=2*v-1
            h=d*s[(j+v-1)%len(s)]
            nxt.update(((j+d,x,y,1-v),(j+d,x+h,y,1-v),(j+d,x,y+h,1-v)))
        front=nxt-seen
        seen.update(front)

def verify(s,k,u,R):
    values=list(bfs(s,k,u,R))
    for n,x in enumerate(values):
        if shell(s,k,u,n)!=x:
            raise AssertionError((s,k,u,n,x))
    L=2*len(s)
    for n in range(1,R-2*L+1):
        assert values[n+2*L]-2*values[n+L]+values[n]==21*len(s)**2-sum(s)**2
    return values

def check():
    count=0
    for name,word in [('4H','+--+'),('6H','+++---'),('9R','++-'),('15R','+++--'),('21R','++++---')]:
        s=signs(word)
        for k,u in product(range(len(s)),range(2)):
            count+=len(verify(s,k,u,36))
        print(name,word,'limite',Fraction(21*len(s)**2-sum(s)**2,8*len(s)**2))
    print(count,'comparações nos cinco politipos')
    extra=0
    for p in range(1,7):
        for s in product((-1,1),repeat=p):
            for u in (0,1):
                extra+=len(verify(s,0,u,12))
    print(extra,'comparações adicionais, períodos de 1 a 6')
    for ref,word,k,u in [('A403005','+--+',1,1),('A403066','+++---',0,1),('A401417','+++---',1,1),('A403291','+++---',1,0)]:
        s=signs(word)
        L=2*len(s)
        a=lambda n: shell(s,k,u,n) if n>=0 else 0
        b=lambda n: a(n)-a(n-L)
        print(ref,'numerador sobre (1-x)^2(1-x^%d)'%L,[b(i)-2*b(i-1)+b(i-2) for i in range(L+3)])

if __name__=='__main__':
    if len(sys.argv)==1:
        check()
    else:
        print(verify(signs(sys.argv[1]),*map(int,sys.argv[2:])))
