from math import isqrt
from pathlib import Path
import csv, json
root=Path(__file__).parent
N=1000000
sieve=bytearray(b'\x01')*(N+1);sieve[:2]=b'\x00\x00'
for i in range(2,isqrt(N)+1):
    if sieve[i]:sieve[i*i:N+1:i]=b'\x00'*((N-i*i)//i+1)
ps=[i for i in range(2,N+1) if sieve[i]]
def factor(n):
    f=[]
    for q in ps:
        if q*q>n:break
        if n%q==0:
            f.append(q)
            while n%q==0:n//=q
    if n>1:f.append(n)
    return f
# New enumeration order: primitive unscaled families, then scale. Cache a small witness pool ordered by hypotenuse.
from math import gcd
pool=sorted({(d*(m*m+n*n),d*(m*m-n*n),2*d*m*n) for m in range(2,23) for n in range(1,m) if gcd(m,n)==1 and (m-n)%2 for d in range(1,65)})
with (root/'prefix_witnesses.csv').open('w',newline='') as f:
    writer=csv.writer(f); writer.writerow(['p','a','b','c']);total=0; largest=(0,)
    for p in ps:
        if p<=7:continue
        fs=factor(p-1)
        for c,a,b in pool:
            if c>=p:raise AssertionError(('no candidate',p))
            A=a*b//2
            if A%p and all(pow(A,(p-1)//q,p)!=1 for q in fs):
                assert a*a+b*b==c*c and 0<a<c<p and 0<b<c<p and a*b%2==0
                writer.writerow([p,min(a,b),max(a,b),c]); total+=1
                if c>largest[0]:largest=(c,p,a,b)
                break
        else:raise AssertionError(('pool exhausted',p))
# Second exact validation, no reliance on the search pool. Independent order via repeated exponent tests.
with (root/'prefix_witnesses.csv').open() as f:
    rows=list(csv.DictReader(f))
    assert [int(r['p']) for r in rows]==[p for p in ps if p>7]
    for row in rows:
        p,a,b,c=map(int,[row['p'],row['a'],row['b'],row['c']]);A=a*b//2
        assert 0<a<b<c<p and a*a+b*b==c*c and a*b%2==0
        order=p-1
        for q in factor(order):
            while order%q==0 and pow(A,order//q,p)==1: order//=q
        assert order==p-1 and pow(A,order,p)==1
result=dict(bound=N,verified=total,largest_hypotenuse=largest,uncovered=[])
(root/'verified_prefix.json').write_text(json.dumps(result,indent=2));print(result)
