from math import comb,factorial,isqrt
from functools import cache
N=201
A=[sum(comb(i,2*k)*factorial(k) for k in range(i//2+1)) for i in range(N)]
for i in range(3,N):
    assert 2*A[i]-4*A[i-1]+(2-i)*A[i-2]+(i-2)*A[i-3]==0
print('A084261',A[:8])
