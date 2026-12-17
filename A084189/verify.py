from math import isqrt
def digits(n,b):
    a=[]
    while n:
        n,r=divmod(n,b); a.append(r)
    return a[::-1]
def ispal(n,b):
    a=digits(n,b); return a==a[::-1]
def verify():
    N=20000
    prime=bytearray([1])*(N+1); prime[:2]=bytes(2)
    for i in range(2,isqrt(N)+1):
        if prime[i]: prime[i*i::i]=bytes((N-i*i)//i+1)
    primes=[i for i in range(2,N+1) if prime[i]]
    pairs=matches=exceptions=0
    for b in range(2,21):
        ps=[p for p in primes if ispal(p,b)]
        for i,p in enumerate(ps):
            for q in ps[i:]:
                pairs+=1
                if not ispal(p*q,b): continue
                matches+=1
                if b+1 in (p,q,p*q): exceptions+=1; continue
                assert digits(p,b)[0]*digits(q,b)[0]<b,(b,p,q)
    assert ispal(3*313,10) and prime[313] and ispal(313,10)
    assert ispal(2*2,3) and 2*2==3+1
    print(dict(bases=19,prime_bound=N,pairs=pairs,palindromic_products=matches,excluded=exceptions))
if __name__=='__main__': verify()
