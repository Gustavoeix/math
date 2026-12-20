"""Erdős 647. Python 3.10+ e SymPy. Execute python erdos647_joint.py.
Para 10**18 < n <= X a lista é suficiente para testar tau(n-k)<=k+2.
Não enumera os n. A lista contém sempre os 120 testes iniciais.
"""
from math import gcd,prod
from functools import cache
from sympy import primerange,divisor_count, divisors
from bisect import bisect_right
D=360360
S=[1,2,3,4,5,6,8,9,10,12,18,20,24]
def power(g,p):
 a=0
 while g%p==0:g//=p;a+=1
 return a
def frontier(pairs):
 y=0;L=[]
 for x,v in sorted(pairs):
  if v>y:
   if L and L[-1][0]==x:L.pop()
   L.append((x,v));y=v
 return L
@cache
def core(g):
 L=[(1,1)]
 for p in [2,3,5,7,11,13]:
  y=1;e=0;B=[]
  while y<=X:
   if (gcd(D//g,p)==1 and y%(p**power(g,p))==0) or ((D//g)%p==0 and y==p**power(g,p)):
    for x,w in L:
     if x*y>X:break
     B.append((x*y,w*(e+1)))
   y*=p;e+=1
  L=frontier(B)
 return L
@cache
def outer(mask):
 L=[]
 Q=[p for i,p in enumerate(P) if not mask>>i&1]
 def rec(i,x,v,cap):
  L.append((x,v))
  for a in range(1,cap+1):
   x*=Q[i]
   if x>X:break
   rec(i+1,x,v*(a+1),a)
 rec(0,1,1,X.bit_length())
 return frontier(L)
@cache
def f(g,mask):
 A=core(g);B=outer(mask);j=len(B)-1;v=0
 for x,w in A:
  while x*B[j][0]>X:j-=1
  v=max(v,w*B[j][1])
 return v

def joint(x):
 global X,P
 assert 10**18<x<=10**24
 X=x;P=list(primerange(17,300));core.cache_clear();outer.cache_clear();f.cache_clear()
 R=P[:13]
 assert R[-1]==67 and prod(P[13:])>X
 assert (1920*67**3)**2+120<10**18
 d=1
 for p in (2,2,3,2,3,5,7,11,13):
  for a in range(1,p):
   assert any(2*divisor_count(gcd(d*a-s,d*p))>s+2 for s in range(1,25))
  d*=p
 assert d==D
 # Os ramos dependem de n modulo 128. Para n=8 mod 16, k=8 e k=24 obrigam n=56 mod 64.
 for r in range(8,128,16):
  if r not in (56,120):
   assert any(2*divisor_count(gcd(r-s,128)*gcd(D//8,s))>s+2 for s in (8,24))
 branches=[(16,16),(56,896),(120,1920)]
 base={int(g):f(int(g),0) for g in divisors(D)}
 L=[k for k in range(1,max(base.values())-2) if base[gcd(k,D)]>k+2]
 # Para cada s, excluir os produtos mínimos de até três primos incompatíveis.
 from itertools import combinations
 rules=[]
 for j,d in branches:
  events=[]
  for s in range(1,121):
   b=d if j==s else gcd(D,s)
   h=next((h for h in (1,2,3) if 2**(h+1)*divisor_count(b)>s+2),None)
   if h is None:continue
   for ids in combinations(range(13),h):
    events.append((prod(R[i] for i in ids),s,sum(1<<i for i in ids)))
  rules.append(events)
 def filter_branch(events):
  # Máscaras agrupados por deslocamento, sem fatorar n-k.
  bad=[0]*(L[-1]+1);groups={}
  for step,s,mask in events:
   for k in range(s+step,len(bad),step):
    if mask.bit_count()==1:bad[k]|=mask
    else:groups.setdefault(k,[]).append(mask)
  def possible(g,k,mask):
   if f(g,mask)<=k+2:return False
   for block in groups.get(k,()):
    if not mask&block:
     return any(possible(g,k,mask|(1<<i)) for i in range(13) if block>>i&1)
   return True
  prior={k for k in L if k<=120 or f(gcd(k,D),bad[k])>k+2}
  final={k for k in prior if k<=120 or possible(gcd(k,D),k,bad[k])}
  return prior,final
 old=set();new=set()
 for events in rules:
  a,b=filter_branch(events)
  old.update(a);new.update(b)
 print(X,len(old),len(new),max(new))
 return sorted(new)
if __name__=='__main__':
 for X in [10**23,10**24]:
  joint(X)
