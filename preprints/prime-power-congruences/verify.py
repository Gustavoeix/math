# Scoped excerpt from the original batch verifier.
from math import gcd, factorial, comb
for p in (2,3,5,7,11,13):
    for k in range(1,5):
        if p**k>3000: break
        if p==2 and k==1: continue
        M=p**k
        s=sum(comb(M,j)*factorial(j-1) for j in range(1,M+1))
        assert s%M==(0 if p==2 else -p**(k-1)%M)

print("A002104: exact finite checks passed.")
