# Scoped excerpt from the original batch verifier.
from itertools import combinations
from math import isqrt
row=[0]*12
for js in combinations(range(13),3):
    word=[int(i in js) for i in range(13)]
    row[sum(a==b for a,b in zip(word,word[1:]))]+=1
assert row[6:9]==[84,72,81] and sum(row)==286

print("A386577: exact finite checks passed.")
