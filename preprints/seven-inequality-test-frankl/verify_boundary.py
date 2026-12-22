from verify import *
def layers(g):
 C=[]
 for j in range(7):
  c={a for a in range(128) if not a>>j&1}
  for b in g:c.update({a|b for a in c})
  C.append(sorted(c))
 return C
def balance(C,m):
 assert len(C)==len(m) and all(type(x)==int and x>=0 for x in m)
 return [sum(u*sum(1 if a>>i&1 else -1 for a in c) for c,u in zip(C,m)) for i in range(7)]
small,g,C,v=json.load(open('boundary.json'))
seen=set()
for L,m in small:
 assert max(balance(layers(L),m))<0 and len(L) in (2,3)
 for p in permutations(range(7)):
  seen.add(tuple(sorted(sum(1<<p[i] for i in range(7) if a>>i&1) for a in L)))
blocks={a for a in range(128) if a.bit_count()==4}
from functools import reduce
assert seen=={b for k in [2,3] for b in combinations(sorted(blocks),k) if reduce(int.__or__,b)==127}
print('small',len(small),len(seen))
assert set(g)<=blocks and len(set(g))==6 and reduce(int.__or__,g)==127
assert C[:7]==layers(g)
w=[19,20,28,30,32,32,29]
s=scores(w)
vals=[sum(s[a] for a in c) for c in C]
assert min(vals[:7])>=0
for c in C:
 assert len(set(c))==len(c) and set(c)<=set(range(128))
 assert all(a|b in set(c) for a in c for b in c+g)
b=balance(C,v)
assert max(b)<0
print(g,vals,b)
