from fractions import Fraction
from collections import Counter
from itertools import product
from math import prod
def R(k):
    return {x for x,c in Counter(Fraction(2*k%m,m) for m in range(1,k+1)).items() if c>=2}
B=[64,81,125,49,121,169,35,55,65,77,91,143,42,66,78,63,99,117,56,88,104,50,75,60,80,90,135,48,54,72]
assert all(len(R(b))>=4 for b in B)
ks=[prod(p**e for p,e in zip([2,3,5,7,11,13],es))
    for es in product(range(6),range(4),range(3),range(2),range(2),range(2))]
assert len(set(ks))==576
assert all(k<=52 or any(k%b==0 for b in B) for k in ks)
assert [k for k in range(1,53) if len(R(k))==3]==[20,25,28,32,33,39,40,44,45,51,52]
print("PASS: exact finite covering")
