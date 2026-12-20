# Scoped excerpt from the original batch verifier.
from itertools import combinations
from math import isqrt
P=167
assert all(P%d for d in range(2,isqrt(P)+1))
assert 13**2%P==2 and 62**2%P==3
bs=tuple((3+u*13+v*62)%P for u in (1,-1) for v in (1,-1))
assert bs==(78,121,52,95)
values=(1,)*4
for i in range(P-1):
    assert sum(values)%P
    assert sum(values)%P==sum(pow(b,i,P) for b in bs)%P
    values=tuple(x*b%P for x,b in zip(values,bs))
assert values==(1,)*4

print("A377113: exact finite checks passed.")
