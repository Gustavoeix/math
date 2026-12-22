from itertools import permutations,combinations
from collections import Counter
import json,gzip,csv
def check(t,yes,no,s):
 if t[0]=='ok':
  used=[0]*128
  for a,b,m in t[1]:
   assert 0<=a<128 and 0<=b<128 and type(m)==int and m>0
   assert a not in no and s[a]<0<s[b] and any(a|z==b for z in yes)
   used[a]+=m;used[b]+=m
  for a in range(128):
   if a not in no:assert used[a]<=s[a] if s[a]>=0 else used[a]==-s[a]
  return 1
 a,left,right=t
 assert 0<=a<128 and a not in yes|no
 return check(left,yes|{a|z for z in yes},no,s)+check(right,yes,no|{a},s)
def scores(w):
 return [sum(x if a>>j&1 else -x for j,x in enumerate(w)) for a in range(128)]
def main():
 blocks=[i for i in range(128) if i.bit_count()==4]
 P=[{x:sum(1<<p[j] for j in range(7) if x>>j&1) for x in blocks} for p in permutations(range(7))]
 seen={};tot=Counter();groups=Counter();leaves=0
 with open('catalogo.csv','w') as f:
  writer=csv.writer(f)
  writer.writerow(['blocos','rotulagens','local','pesos ou multiplicidades','folhas'])
  for line in gzip.open('cert.gz','rt'):
   g,n,kind,w,t=json.loads(line)
   orbit={tuple(sorted(p[x] for x in g)) for p in P}
   assert len(orbit)==n and min(orbit)==tuple(g) and seen.keys().isdisjoint(orbit)
   seen.update(dict.fromkeys(orbit,kind))
   core={0}
   for b in g:core|={a|b for a in core}
   assert 127 in core
   count=0
   layers=[]
   for j in range(7):
    layers.append(sorted({a|b for b in core for a in range(128) if not a& (1<<j)}))
   if kind=='Y':
    assert len(w)==7 and all(type(x)==int and x>=0 for x in w) and sum(w)>0
    s=scores(w)
    assert all(sum(s[a] for a in C)>=0 for C in layers)
    count=check(t,core,set(),scores(w));leaves+=count
    print(g,n,w,count)
   else:
    assert kind=='N' and len(w)==len(t)
    assert w==layers
    balance=[0]*7
    for row,m in zip(w,t):
     C=set(row)
     assert len(C)==len(row) and C<=set(range(128)) and type(m)==int and m>=0
     assert all(a|b in C for a in C for b in C.union(g))
     for j in range(7):balance[j]+=m*sum(1 if a>>j&1 else -1 for a in C)
    assert max(balance)<0
   writer.writerow([g,n,kind,w if kind=='Y' else t,count])
   tot[len(g),kind]+=n;groups[len(g),kind]+=1
 for k in [4,5]:
  for g in combinations(blocks,k):
   if (g[0]|g[1]|g[2]|g[3]|g[-1])==127:assert g in seen
 print(groups,tot,leaves)
 F=[23,46,57,75,92]
 assert seen[tuple(F)]=='Y'
 for size in [1,2,3,4]:
  c=Counter()
  for a in F:
   for b in set(blocks)-set(F):
    if (a^b).bit_count()==2*size:c[seen.get(tuple(sorted(set(F)-{a}|{b})),'outside')]+=1
  print(size,c)
if __name__=='__main__':main()
