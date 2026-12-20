# Scoped excerpt from the original batch verifier.
from math import isqrt
def rotate(x):
    s=str(x);h=len(s)//2
    return int(s[-h:]+s[h:len(s)-h]+s[:h]) if h else x
xs=[10010905789,15800815799,31600631599,63200263199,126399526399]
assert all(a+rotate(a)==b for a,b in zip(xs,xs[1:]))
assert all(x%2 and all(x%d for d in range(3,isqrt(x)+1,2)) for x in xs)
assert (xs[-1]+rotate(xs[-1]))%2==0
print('A086004: exemplo conhecido de quatro passos rechecado por divisão inteira.')

print("A086004: exact finite checks passed.")
