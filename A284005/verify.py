from math import comb,factorial,isqrt
from functools import cache
@cache
def a(n):
 return 1 if not n else (1+n.bit_count())*a(n//2)
for n in range(2,100001):
 l=n.bit_length()-1
 m=n-2**l
 assert a(n)==2*a(m)+sum(a(m|1<<i) for i in range(l))
print("OK")
