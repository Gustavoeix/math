from math import prod, gcd
from itertools import combinations
def partitions(n, lo=3):
    if n >= lo:
        yield (n,)
    for d in range(lo, int(n**0.5)+1, 2):
        if n%d == 0:
            for tail in partitions(n//d,d):
                yield (d,)+tail
P=(2,3,5,11,19)
rows=[(p,prod(q**((f-1)//2) for q,f in zip(P,sorted(p,reverse=True)))) for p in partitions(567)]
assert len(rows)==12 and min(v for p,v in rows)==23760
M=17160
assert gcd(M,7*17*23)==1 and M==2**3*3*5*11*13
assert 7**2+23**2==2*17**2 and 3*7*3**4==1701
assert (17*M)**2==85100558400 < (13*23760)**2==95406854400
print("Exact partition and witness checks passed.")
