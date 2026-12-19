# Scoped excerpt from the original batch verifier.
from math import isqrt
for p in (2,3,5,7,13,17):
    q=(1<<p)-1
    assert all(q%d for d in range(2,isqrt(q)+1))
assert all(pow(2**p,340,341)==1 for p in (2,3,5,7,11,13,17,19))
assert pow(2**11,68,69)==1

print("A090086: exact finite checks passed.")
