from math import comb, factorial, isqrt
P=[2,5,13,29,31,37,41,43,53,71,97]
def cat(k): return comb(2*k,k)//(k+1)
def residues(p):
    assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    b=[0]+[factorial(k-1)*cat(k)%p for k in range(1,p+1)]
    a=[1]
    for n in range(1,p+1):
        a.append(sum(comb(n-1,k-1)*b[k]*a[n-k] for k in range(1,n+1))%p)
    assert a[p]==p-1
    return a[:-1]
def verify():
    a=[1]; b=[0]+[factorial(k-1)*cat(k) for k in range(1,97)]
    for n in range(1,97): a.append(sum(comb(n-1,k-1)*b[k]*a[n-k] for k in range(1,n+1)))
    assert a[:8]==[1,1,3,17,149,1809,28399,550297]
    primes=[p for p in range(2,501) if all(p%d for d in range(2,isqrt(p)+1))]
    good=[]
    for p in primes:
        r=residues(p)
        if 0 not in r: good.append(p)
        if p in P: assert all(r) and r==[v%p for v in a[:p]]
    assert set(P)<=set(good)
    print(dict(required_residues=sum(P),primes_tested=len(primes),nondividing_primes=good))
if __name__=='__main__': verify()
