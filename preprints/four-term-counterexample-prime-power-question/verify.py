from math import gcd
def valid(w):
    return sorted(sum(gcd(x,y)>1 for j,y in enumerate(w) if i!=j)
                  for i,x in enumerate(w))==[0,2,2,2]
a=[1,2,4,6]
assert valid(a)
while len(a)<103:
    x=1
    while x in a or not valid(a[-3:]+[x]): x+=1
    a.append(x)
expected=[1,2,4,6,5,8,12,14,11,10,16,18,7,20,15,24,13,3,9,21,17,27,30,33,19,22,36,26,23,28,32,34,25,38,42,44,29,40,46,48,31,50,45,35,37,55,60,65,41,39,52,54,43,56,58,62,47,64,66,68,49,51,72,57,53,63,69,75]
assert a[:68]==expected and len(set(a))==103
assert a[97:103]==[99,81,87,91,93,108]
assert all(all(x in a[:i] or not valid(a[i-3:i]+[x]) for x in range(1,a[i])) for i in range(4,103))
print("PASS",a[99:103])
