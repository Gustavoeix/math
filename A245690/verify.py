from math import isqrt, prod
def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
Q = [q for q in range(2,2348) if prime(q)]
def pbelow(p): return prod(q for q in Q if q<p)
def dnext(n,p): return next(d for d in range(p+1, 2*p+1) if n%d==0)
assert 239 in Q and 2347 in Q
witnesses = {}
for p in Q:
    if 7 <= p < 239:
        P = pbelow(p)
        witnesses[p] = next(d for d in range(p+1,p+6) if P%d == 0)
P = pbelow(239)
n0 = 7*P
other = pbelow(2347)
assert P%246 == 0 and n0%239 != 0 and dnext(n0,239)==245
assert 245 == 5*7**2 and other%239 == 0 and other%n0 != 0
assert other%2347 != 0 and dnext(other,2347)==2353
print("n0:", n0, "checked primes:",len(witnesses),"other digits:",len(str(other)))
print(witnesses)
