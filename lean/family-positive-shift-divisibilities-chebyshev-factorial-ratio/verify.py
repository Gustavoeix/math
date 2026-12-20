# Scoped excerpt from the original batch verifier.
from math import gcd, factorial, comb
def F(s):
    return s-s//2-s//3-s//5+s//30
assert {F(s) for s in range(30)} == {0,1}

print("A211417: exact finite checks passed.")
