# Scoped excerpt from the original batch verifier.
from math import gcd, factorial, comb
a=2
for n in range(2,20000):
    a+=gcd(n if n%2 else n-2,a)
    assert n<5 or 3*n-3<=2*a<=4*n-6

print("A167493: exact finite checks passed.")
