from math import comb, lcm

def factors(m):
    out=[]; p=2
    while p*p<=m:
        if m%p==0:
            e=0
            while m%p==0: m//=p; e+=1
            out.append((p,e))
        p+=1
    if m>1: out.append((m,1))
    return out

def carmichael(m):
    return lcm(*(2**(e-2) if p==2 and e>=3 else (p-1)*p**(e-1) for p,e in factors(m)))

def sequence(m,N):
    a=[1%m]
    for n in range(1,N+1):
        v=(-1)**n-sum((-1)**(n-i)*comb(2*n,2*i)*pow(9,n-i,m)*a[i] for i in range(n))
        a.append(v%m)
    return a

def verify():
    shifts=spectral=primes=0
    assert sequence(10**20,5)==[1,8,352,38528,7869952,2583554048]
    for m in range(2,101):
        N=(max(e for p,e in factors(m))+1)//2; T=carmichael(m)
        a=sequence(m,N+2*T+10)
        for n in range(N,len(a)-T):
            assert a[n]==a[n+T]; shifts+=1
    for p in range(3,201,2):
        if factors(p)!=[(p,1)]: continue
        c=[0]*p
        for j in range(p):
            for s in (1,2): c[(3*j+s)%p]+=(-1)**j
        c=[v*pow(2,-1,p)%p for v in c]
        assert all(c[r]==c[-r%p] for r in range(p))
        bases=[(-4*r*r%p,2*c[r]%p) for r in range(1,(p+1)//2) if c[r]]
        T=(p-1)//2 if p%4==1 else p-1
        if p>5: assert 4*len(bases)>p-1
        a=sequence(p,2*T+2)
        for n in range(1,len(a)):
            assert a[n]==sum(w*pow(b,n,p) for b,w in bases)%p; spectral+=1
        assert lcm(*(next(i for i in range(1,p) if pow(b,i,p)==1) for b,w in bases))==T
        assert all(a[n]==a[n+T] for n in range(1,T+1))
        assert all(any(a[n]!=a[n+d] for n in range(1,T+1)) for d in range(1,T))
        primes+=1
    print(dict(moduli=99,shifts=shifts,odd_primes=primes,spectral=spectral))
if __name__=='__main__': verify()
