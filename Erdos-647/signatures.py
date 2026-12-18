from erdos647_check import S,patterns,d,tau
from math import gcd
total=0
for j,z in patterns():
    for k in S+(j,):
        g=d(k,z)
        assert 4*tau(g)>k+2
        assert 3*tau(g)>k+2 or any(all((g*y*y+k)%q for y in range(q)) for q in (8,9,5,7,11,13))
        total+=1
assert total==415*14
print(total,"square tests passed")
