import itertools,json,gzip,sys,collections
P=list(itertools.permutations(range(7)))
idx=json.load(open(sys.argv[1]))
lookup={tuple(sorted(r['A'])):r for r in idx if r['n']==7 and r['blocks'] in [4,5]}
print(collections.Counter(r['status'] for r in lookup.values()))
out=[]
for line in gzip.open('cert.gz'):
 g,n,k,w,t=json.loads(line)
 for p in P:
  y=tuple(sorted(sum(1<<p[i] for i in range(7) if b>>i&1) for b in g))
  if y in lookup:
   r=lookup[y]
   assert (r['status']=='FC')==(k=='Y')
   if k=='Y':print(g,r['record'],r['weight_sum'],sum(w))
   out.append([g,p,y,r['status'],r['record']])
   break
 else:raise ValueError(g)
assert len({r[-1] for r in out})==151
json.dump(out,open('correspondencias.json','w'))
print(len(out))
