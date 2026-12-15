from math import isqrt,lcm
families=[[36,16,271,[[67,0,5,[1]],[271,0,1,[0]]]],[84,22,523,[[67,0,5,[0]],[523,0,1,[0]]]],[138,6,1669,[[67,0,5,[2]],[1399,0,29,[22]],[1669,0,1,[0]]]]]
def primes(Q):
    a=[p for p in range(2,Q+1) if all(p%d for d in range(2,isqrt(p)+1))]
    s=[True]*(Q+1);s[0]=s[1]=False
    for d in range(2,isqrt(Q)+1):
        if s[d]:
            for j in range(d*d,Q+1,d):s[j]=False
    assert a==[p for p in range(Q+1) if s[p]] and a[-1]==Q
    return a
def orbit(z,step,hit):
    seen={};hs=[]
    while z not in seen:
        i=len(seen);seen[z]=i
        if hit(z):hs.append(i)
        z=step(z)
    s=seen[z];return s,len(seen)-s,hs
def at(i,s,L,hs):return (i if i<s else s+(i-s)%L) in hs
for A,B,Q,expected in families:
    result=[];states=altstates=0
    for p in primes(Q)[1:]:
        b=pow(2,A,p-1)
        s,L,hs=orbit(pow(2,B,p-1),lambda z:z*b%(p-1),
                     lambda z:(pow(2,z+2,p)+3)%p==0)
        t,M,ks=orbit(pow(2,1<<B,p),lambda y:pow(y,1<<A,p),
                     lambda y:(4*y+3)%p==0)
        assert all(at(i,s,L,hs)==at(i,t,M,ks) for i in range(max(s,t)+lcm(L,M)))
        if hs:result.append([p,s,L,hs])
        states+=s+L;altstates+=t+M
    assert result==expected
    if Q==2251:assert (states,altstates)==(7195,7112)
    print(Q,states,altstates,result)
print("PASS")
