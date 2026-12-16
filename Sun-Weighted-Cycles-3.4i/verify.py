from itertools import permutations, combinations
def labels(order):
    return tuple((a+2*b)%7 for a,b in zip(order,order[1:]+order[:1]))
for A in combinations(range(7),5):
    for tail in permutations(A[1:]):
        v=labels((A[0],)+tail)
        assert len(set(v))<5
        if A==(0,1,2,3,4): print(tail,v)
print("All 24 normalized cycles and all 21 five-element subsets checked.")
