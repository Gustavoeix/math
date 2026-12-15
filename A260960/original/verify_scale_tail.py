from pathlib import Path
from math import isqrt
from array import array
import csv,json
root=Path(__file__).parent; N=2_000_000
# Smallest prime factor sieve; independent prime enumeration and order computation.
spf=array('I',range(N+1))
for i in range(2,isqrt(N)+1):
 if spf[i]==i:
  for j in range(i*i,N+1,i):
   if spf[j]==j:spf[j]=i
ps=[p for p in range(1_000_001,N+1) if spf[p]==p]
def order(a,p):
 n=p-1;v=n
 while v>1:
  q=spf[v]
  while v%q==0:v//=q
  while n%q==0 and pow(a,n//q,p)==1:n//=q
 return n
with (root/'tail_witnesses.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','a','b','c'])
 for p in ps:
  r=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
  if r==2:
   a,b,c=next((a,b,c) for a,b,c in [(5,12,13),(8,15,17)] if pow(a*b//2,(p-1)//2,p)==p-1)
  else:a,b,c=r,(r*r-1)//2,(r*r+1)//2
  t=next(t for t in range(1,(p-1)//c+1) if order(a*b//2*t*t,p)==p-1)
  a,b,c=t*a,t*b,t*c
  assert 0<a<c<p and 0<b<c<p and a*a+b*b==c*c and a*b%2==0 and order(a*b//2,p)==p-1
  w.writerow([p,a,b,c])
res={'lower_exclusive':1000000,'bound':N,'verified':len(ps),'uncovered':[]}
(root/'verified_tail.json').write_text(json.dumps(res,indent=2));print(res)
