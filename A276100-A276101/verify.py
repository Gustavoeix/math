# Scoped excerpt from the original batch verifier.
from math import gcd, factorial, comb
def F(s):
    return s-s//2-s//3-s//5+s//30
assert {F(s) for s in range(30)} == {0,1}
for k in (2,3,5):
    for t in range(1,k):
        assert F(30*t//k-1)==1
        for s in range(30):
            assert F(s)+(s%k<t)-(s<30*t//k)>=0
    c=30//k
    d,e={2:(5,3),3:(5,2),5:(3,2)}[k]
    for n in range(31):
        from math import prod
        h=(c-1)*n//k
        assert (factorial(c*n)*k**h)%(factorial(d*n)*factorial(e*n)*prod(n+k*j for j in range(1,h+1)))==0

print("A276100-A276101: exact finite checks passed.")
