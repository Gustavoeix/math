from fractions import Fraction as F
from math import isqrt,comb
from itertools import combinations,permutations
S=10**9
def lo(x):
    x=F(x);return F(isqrt(x.numerator*S*S//x.denominator),S)
for D in range(5,9):
    n=D+1;f1=lo(D)/(D+1);f2=lo(2*D)/(D+2)
    assert ((n-3)*f1+3*f2)**2>n
    assert ((D-2)*lo(F(1,D))+2*lo(F(1,2*D))+F(1,2))**2>n
for D in range(4,9):
    n=D+2;w=F(1,2)+F(1,D)
    assert ((n-w)*lo(D)/(D+1)+w*lo(2*D)/(D+2))**2>n
def charpoly(A):
    n=len(A);c=[0]*(n+1)
    for p in permutations(range(n)):
        s=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        k=0
        for i,j in enumerate(p):
            if i==j:k+=1
            elif A[i][j]:s=-s
            else:s=0;break
        c[k]+=s
    return c
conn=stars=checked=0
for n in range(2,6):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        E=[e for i,e in enumerate(edges) if mask>>i&1]
        A=[[0]*n for _ in range(n)]
        for i,j in E:A[i][j]=A[j][i]=1
        reach={0}
        for _ in range(n):reach|={j for i in reach for j in range(n) if A[i][j]}
        if len(reach)!=n:continue
        conn+=1;d=list(map(sum,A))
        if len(E)==n-1 and max(d)==n-1:stars+=1;continue
        r=sum((lo(F(1,d[i]*d[j])) for i,j in E),F(0))
        b=r*r-(n-1);c=charpoly(A)
        a=[sum(c[k]*comb(k,j)*b**(k-j) for k in range(j,n+1)) for j in range(n+1)]
        signs=[1 if x>0 else -1 for x in a if x]
        assert sum(x!=y for x,y in zip(signs,signs[1:]))<=1
        checked+=1
assert (conn,stars,checked)==(771,13,758)
print("PASS",conn,stars,checked)
