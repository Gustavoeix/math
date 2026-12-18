from math import gcd,isqrt
def tau(x):
    return 2*sum(x%i==0 for i in range(1,isqrt(x)+1))-(isqrt(x)**2==x)
M=1
for p in [2,2,3,2,3,5,7,11,13]:
    for r in range(1,p):
        assert any(2*tau(gcd(r*M-k,p*M))>k+2 for k in range(1,25))
    M*=p
assert M==360360 and tau(M)==192
for b,S in [(3,[0,2519]),(4,[0,1260,2518,2519])]:
    assert [a for a in range(2520) if all(2*tau(gcd(a-k,2520))<=k+b for k in range(1,61))]==S
F={n:max(tau(m)+m for m in range(1,n))-n for n in range(2,1080)}
assert [F[i] for i in (120,121,1078,1079)]==[3,15,5,11]
for b,c,l in [(4,32,120),(6,84,1078)]:
    A=[n for n in F if F[n]<=b]
    assert (len(A),max(A))==(c,l)
print("OK")
