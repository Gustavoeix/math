from math import comb,factorial,isqrt
from functools import cache
x,y=1,0
S0=0; rec=[]
for k in range(1,1000001):
 S0+=(-1)**(isqrt(2*k*k)-k)
 if S0>len(rec):
  rec.append(k)
  x,y=x+2*y,x+y
  assert k==(x if len(rec)%2 else y)
print('OK',rec)
