import csv,sympy
with open('witnesses.txt','w') as out:
 for f in ['prefix_witnesses','tail_witnesses','medium_exceptions','wheel_exceptions']:
  for row in csv.DictReader(open(f+'.csv')):
   p,a,b,c=[int(row[x]) for x in ('p','a','b','c')]
   print(p,min(a,b),max(a,b),c,*(q for q,e in sympy.factorint(p-1).items() for _ in range(e)),file=out)
