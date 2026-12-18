"""Erdős 647: lista suficiente para candidatos 10**18 < n <= X.
Python 3.9+ e SymPy. Execute python erdos647_sparse.py para os dois exemplos.
Não testa a existência de soluções. offsets(X) devolve os deslocamentos.
"""
from math import gcd,prod
from functools import cache
from sympy import primerange,divisors,divisor_count
D=360360
small=(2,3,5,7,11,13)
P=tuple(primerange(17,68))
S=(1,2,3,4,5,6,8,9,10,12,18,20,24)
def gate():
    d=1
    for p in [2,2,3,2,3,5,7,11,13]:
        for j in range(1,p):
            assert any(2*divisor_count(gcd(j*d-k,d*p))>k+2 for k in range(1,25))
        d*=p
    assert d==D and D**2+24<10**18
    assert all(D%s==0 and 4*divisor_count(s)>s+2 for s in S)
    assert (max(P)*max(S))**2+24<10**18

def frontier(pairs):
    # Descartar pares dominados em custo e número de divisores.
    v=0
    out=[]
    for x,neg in sorted((x,-w) for x,w in pairs):
        if -neg>v:
            v=-neg
            out.append((x,v))
    return out

def offsets(X):
    assert 10**18<X<=10**24
    gate()
    primes=tuple(primerange(17,300))
    assert prod(primes[len(P):])>X
    @cache
    def core(g):
        A=[(1,1)]
        for p in small:
            B=[]
            v=1
            while g%(v*p)==0:
                v*=p
            y=v
            while y<=X:
                w=int(divisor_count(y))
                for x,t in A:
                    if x*y>X:break
                    B.append((x*y,t*w))
                if (D//g)%p==0:break
                y*=p
            A=frontier(B)
        return A
    @cache
    def outside(mask):
        Q=[p for i,p in enumerate(primes) if not (mask>>i)&1]
        B=[]
        def rec(i,x,w,cap):
            B.append((x,w))
            for a in range(1,cap+1):
                x*=Q[i]
                if x>X:break
                rec(i+1,x,w*(a+1),a)
        rec(0,1,1,X.bit_length())
        return frontier(B)
    @cache
    def maximum(g,mask):
        B=outside(mask)
        j=len(B)-1
        ans=0
        for x,t in core(g):
            while x*B[j][0]>X:j-=1
            ans=max(ans,t*B[j][1])
        return ans
    base={int(g):maximum(int(g),0) for g in divisors(D)}
    M=max(base.values())
    L=[k for k in range(1,M-2) if base[gcd(k,D)]>k+2]
    print('X, M, após mdc:',X,M,len(L))
    forbidden=[{s%p for s in S} for p in P]
    for h in (5,9,len(P)):
        def mask(k):
            return sum(1<<i for i in range(h) if k%P[i] in forbidden[i])
        L=[k for k in L if k<=120 or maximum(gcd(k,D),mask(k))>k+2]
        print('primos, quantidade, máximo:',h,len(L),L[-1])
    results=set()
    for j,d in [(16,16),(56,896),(120,1920)]:
        assert 4*divisor_count(d)>j+2 and (d*max(P))**2+j<10**18
        forbidden=[{s%p for s in S+(j,)} for p in P]
        keep=[k for k in L if k<=120 or maximum(gcd(k,D),mask(k))>k+2]
        print('ramo, quantidade, máximo:',j,len(keep),keep[-1])
        results.update(keep)
    print('união:',len(results),max(results))
    return sorted(results)
if __name__=='__main__':
    for X in (10**23,10**24):
        L=offsets(X)
        print('últimos dez:',L[-10:])
