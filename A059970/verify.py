from functools import lru_cache
@lru_cache(None)
def mul(a,b):
    if a>b: return mul(b,a)
    if a==0: return 0
    if a==1: return b
    seen={mul(i,b)^mul(a,j)^mul(i,j) for i in range(a) for j in range(b)}
    v=0
    while v in seen: v+=1
    return v
F=[1]
for k in range(1,24): F.append(mul(F[-1],k))
for n in range(1,5):
    assert F[2**n-1]==1 and F[2**n+2**(n-1)-1]==2
print("Finite nim-factorial checks passed (n=1,...,4).")
