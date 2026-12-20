"""Independent exact order audit of every witness and independent prime-count check."""
from pathlib import Path
from math import isqrt
import csv,json
from sympy import primepi,isprime
R=Path(__file__).parent; meta=json.loads((R/'medium_pilot.json').read_text())
N=meta['bound'];limit=isqrt(N);s=bytearray(b'\1')*(limit+1);s[:2]=b'\0\0'
for i in range(2,isqrt(limit)+1):
 if s[i]:s[i*i::i]=b'\0'*(((limit-i*i)//i)+1)
ps=[i for i in range(2,limit+1) if s[i]]
def factors(n):
 for q in ps:
  if q*q>n:break
  if n%q==0:
   yield q
   while n%q==0:n//=q
 if n>1:yield n
assert int(primepi(N)-primepi(meta['lower_exclusive']))==meta['primes']
last=meta['lower_exclusive'];cnt=0;largest=0
with (R/'medium_exceptions.csv').open() as f:
 for row in csv.DictReader(f):
  p,a,b,c,t,r=(int(row[k]) for k in ('p','a','b','c','scale','least_nonresidue'))
  assert last<p<=N and isprime(p);last=p
  assert 0<a<c<p and 0<b<c<p and a*a+b*b==c*c and a*b%2==0
  A=a*b//2;order=p-1
  for q in factors(p-1):
   while order%q==0 and pow(A,order//q,p)==1:order//=q
  assert order==p-1
  assert pow(r,(p-1)//2,p)==p-1 and all(pow(q,(p-1)//2,p)==1 for q in ps if q<r)
  cnt+=1;largest=p
assert cnt==meta['exact_witnesses'];assert meta['covered_by_sieve']+cnt==meta['primes']
res=dict(verified_witnesses=cnt,independent_prime_count=meta['primes'],largest_exception=largest,uncovered=[])
(R/'verified_medium.json').write_text(json.dumps(res,indent=2));print(res)
