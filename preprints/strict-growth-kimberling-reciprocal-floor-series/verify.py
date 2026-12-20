from fractions import Fraction as F
from math import isqrt
D=[(-1)**j*isqrt(11*(j+1)**2//4) for j in range(33)]
a=[1]
for i in range(1,11):
    a.append(-sum(a[i-j]*D[j] for j in range(1,i+1)))
    assert 2*a[i]>3*a[i-1]
p=[4]+[4*a[j]-7*a[j-1] for j in range(1,11)]
assert p==[4,5,-1,1,5,1,-2,0,3,4,5]
q=F(2,3)
assert sum(abs(sum(c*D[j-i] for i,c in enumerate(p)))*q**(j-1) for j in range(11,33))<F(9,10)
assert 62*q**32*108<F(1,50)
print("OK")
