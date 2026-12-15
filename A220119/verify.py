from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def L(n,j):return sum(C(n,k)**2*C(n+k,n)*C(j+k,n) for k in range(n+1))
def R(n,j):return sum(C(j,k)*C(n+k,n)**2*C(2*n-j,n-j+k) for k in range(j+1))
for n in range(61):
    assert all(L(n,j)==R(n,j) for j in range(n+1))
published=[1,12,804,88680,12386340,1985320512,348219006744,65085592725648]
for n,v in enumerate(published):
    assert sum(C(n,j)**2*C(n+j,n)*L(n,j) for j in range(n+1))==v
print("PASS: finite checks")
