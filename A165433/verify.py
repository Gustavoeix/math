from math import comb,factorial,isqrt
from functools import cache
A=[];B=[];C=[]
for n in range(151):
 A.append(sum(comb(n,k)*factorial(k//2) for k in range(n+1)))
 B.append(sum(comb(n-k,k)*factorial(2*k)//(2**k*factorial(k)) for k in range(n//2+1)))
 C.append(2*comb(2*n+1,n+1)-2**n)
 if n>=3:
  assert 2*A[n]-4*A[n-1]+(2-n)*A[n-2]+(n-1)*A[n-3]==0
  assert 2*B[n]-3*B[n-1]+(3-2*n)*B[n-2]+(2*n-3)*B[n-3]==0
  assert (n+1)*C[n]-2*(4*n+1)*C[n-1]+4*(5*n-3)*C[n-2]+8*(3-2*n)*C[n-3]==0
print("OK")
