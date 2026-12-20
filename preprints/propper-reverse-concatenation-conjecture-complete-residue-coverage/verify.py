from math import isqrt
for p in range(7,200):
    if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
    B=10%p
    t=next(j for j in range(1,p) if pow(B,j,p)==1)
    S=sum(pow(B,i,p) for i in range(t))%p
    W=sum(i*pow(B,i,p) for i in range(t))%p
    assert S==0 and W*(B-1)%p==t and W!=0
    assert len({j*W%p for j in range(p)})==p
print("Finite geometric-sum diagnostics passed.")
