from fractions import Fraction as Q
from math import factorial,comb
import json

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def poly(k):
    r=k+1; p=[0]; rising=[1]
    for d in range(r):
        j=r-d; c=factorial(j-1)*comb(r,j)*(2**j-1)
        p=add(p,[c*x for x in rising]); rising=mul(rising,[d,1])
    return p

def evaluate(p,n):
    t=0
    for c in reversed(p):t=t*n+c
    return t

def alternate(n,r):
    # Independent expansion: -log(1-t/(1-t)) gives this binomial sum.
    return sum(Q(factorial(r)*comb(n+r-1,r-j),j) for j in range(1,r+1))

def interpolation(values):
    # Newton forward differences in falling factorial basis, independent of formula.
    p=[Q(0)]; basis=[Q(1)]; row=list(values)
    for d in range(len(values)):
        p=add(p,[row[0]*x/factorial(d) for x in basis]);basis=mul(basis,[-d,1]);row=[b-a for a,b in zip(row,row[1:])]
    return p
published=[[1],[3,2],[14,12,3],[90,82,30,4],[744,680,285,60,5],[7560,6788,2985,760,105,6],[91440,80136,35532,9870,1715,168,7],[1285200,1098984,482300,138796,27160,3444,252,8],[20603520,17227584,7425492,2152584,447405,65520,6342,360,9]]
for k in range(31):
    p=poly(k); assert len(p)==k+1 and p[-1]==k+1 and all(c>=0 for c in p)
    if k<len(published):assert p==published[k]
    assert p==interpolation([alternate(n,k+1) for n in range(k+1)])
    for n in range(101):assert evaluate(p,n)==alternate(n,k+1)
print(json.dumps(dict(status='PASS',orders=31,points=31*101,published_rows=len(published),interpolation_orders=31,edge_zero=True,arithmetic='exact integers and Fraction')))
