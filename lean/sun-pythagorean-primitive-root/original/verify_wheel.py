import csv,json
from pathlib import Path
from sympy import isprime,factorint
R=Path(__file__).parent
seen=set();counts=[0,0,0];mx=0
for row in csv.DictReader((R/'wheel_exceptions.csv').open()):
 p,r,t,a,b,c=map(int,[row[k] for k in ['p','r','t','a','b','c']]);assert p not in seen and isprime(p);seen.add(p)
 i=0 if p<10**10 else 1 if p<10**11 else 2;counts[i]+=1
 assert 10**9<p<10**12 and r>[37,61,109][i] and 0<a<c<p and 0<b<c and a*a+b*b==c*c and a*b%2==0
 assert a==t*r and b==t*(r*r-1)//2 and c==t*(r*r+1)//2
 g=a*b//2;order=p-1
 for q in factorint(p-1):
  while order%q==0 and pow(g,order//q,p)==1:order//=q
 assert order==p-1
 mx=max(mx,t)
assert counts==[int(x.split()[3]) for x in (R/'wheel_gap.txt').read_text().splitlines()]
res=dict(witnesses=len(seen),counts=counts,max_scale=mx)
(R/'verified_wheel.json').write_text(json.dumps(res,indent=2));print(res)
