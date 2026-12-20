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
def stirling(n,k):
    if n==0:return int(k==0)
    if k==0:return 0
    return k*stirling(n-1,k)+stirling(n-1,k-1)
def alpha(m):return 4*((m+1)//2)-1 if m%2 else 3*m
for n in range(9):
    mom=2**n*sum(stirling(n,k)*Fraction(prod(4*j+3 for j in range(k)),2**k) for k in range(n+1))
    assert stieltjes(n,alpha)==mom

print("A365794: exact finite checks passed.")
