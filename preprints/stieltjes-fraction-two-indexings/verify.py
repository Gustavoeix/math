# Scoped excerpt from the original batch verifier.
from fractions import Fraction
from math import comb,factorial,gcd,isqrt,lcm,prod
from collections import defaultdict
def stieltjes(n,alpha):
    z={0:Fraction(1)}
    for _ in range(2*n):
        nxt=defaultdict(Fraction)
        for h,w in z.items():
            nxt[h+1]+=w
            if h:nxt[h-1]+=w*alpha(h)
        z=nxt
    return z[0]
def rb(n):return Fraction(1) if n==0 else 1+prod(Fraction(2**j+1,2**j-1) for j in range(1,n))
def ashift(m):
    n=(m+1)//2
    return 2**(n-1)*(1+2**n) if m%2 else 2**n*(2**n-1)
def apresent(m):
    n=(m+1)//2
    if m%2:return 2**(n-1)*(1+2**(n-1))*rb(n-1)/rb(n)
    return 2**(n-1)*(2**n-1)*rb(n+1)/rb(n)
for n in range(9):
    assert stieltjes(n,ashift)==prod(1+2**j for j in range(1,n+1))
    assert stieltjes(n,apresent)==(prod(1+2**j for j in range(n))+(n==0))//2

print("A028362: exact finite checks passed.")
