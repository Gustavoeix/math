# Scoped excerpt from the original batch verifier.
from math import gcd, factorial, comb
from fractions import Fraction
nums=[(n, f.numerator) for n in range(1,24)
      if (f:=Fraction(factorial(n),sum(d for d in range(1,n+1) if n%d==0))).denominator>1]
assert nums==[(2,2),(3,3),(4,24),(9,362880),(16,20922789888000)]

print("A390836: exact finite checks passed.")
