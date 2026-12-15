from math import comb
N=14020
E=[]
for j in range(1,N+1):
    a,b=j*(3*j-1)//2,j*(3*j+1)//2
    if a>N:break
    E.append((a,(-1)**j))
    if b<=N:E.append((b,(-1)**j))
E.sort()
num={0:1};num.update({2*g:s for g,s in E if 2*g<=N})
q=[]
for n in range(N+1):
    v=num.get(n,0)
    for g,s in E:
        if g>n:break
        v-=s*q[n-g]
    q.append(v)
r=[1]+[0]*N
for j in range(1,N+1,2):
    for i in range(j,N+1):r[i]+=r[i-j]
assert q==r
a=q
for k in range(1,21):
    a=[b-c for c,b in zip(a,a[1:])]
    if k>=9:
        assert [n for n in range(14000) if not a[n]]==([46] if k==12 else [])
        c=[(-1)**(k-i)*comb(k,i) for i in range(k+1)]
        assert all(a[n]==sum(v*q[n+i] for i,v in enumerate(c)) for n in range(14000))
assert 8**133>3**133*2**23*200**21
print("PASS: sole zero (12,46)")
