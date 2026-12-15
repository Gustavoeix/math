from math import gcd,prod
import json
from pathlib import Path

def partitions(n, cap):
    if n==0:
        yield ()
    for a in range(min(n,cap),1-1,-1):
        for tail in partitions(n-a,a):yield (a,)+tail
p=(2,3,5,11,19,23)
rows=[(part,prod(q**((3**a-1)//2) for q,a in zip(p,part))) for part in partitions(6,6)]
base=min(m for _,m in rows)
assert base==50160
# independent exhaustive sieve over possible smaller roots
spf=list(range(base+1))
for i in range(2,int(base**.5)+1):
    if spf[i]==i:
        for j in range(i*i,base+1,i):
            if spf[j]==j:spf[j]=i

def tau_square(n):
    t=1
    while n>1:
        p=spf[n]; a=0
        while n%p==0:n//=p;a+=1
        t*=2*a+1
    return t
assert next(m for m in range(1,base+1) if gcd(m,7*13*17)==1 and tau_square(m)==729)==base
m=34320; roots=[m*q for q in (7,17,23)]; squares=[r*r for r in roots]
def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p+=1
    if n>1:f[n]=f.get(n,0)+1
    return f
assert all(prod(e+1 for e in factor(s).values())==2187 for s in squares)
assert squares[0]+squares[2]==2*squares[1] and squares[1]<(13*base)**2
cert=dict(n=365,divisors=2187,m_min=base,m_alt=m,roots=roots,squares=squares,difference=squares[1]-squares[0],prediction=(13*base)**2,partitions=[dict(parts=t,minimum=str(v)) for t,v in rows],factorizations=[factor(s) for s in squares],sieve_bound=base)
Path('certificate.json').write_text(json.dumps(cert,indent=2));print(json.dumps(cert,indent=2))
