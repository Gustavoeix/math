"""Python 3 + g++ (C++17). Run with python erdos647_check.py.
Finite checks only. Existence of prime tuples is conditional on Dickson.
The offsets z mean n = -z modulo the appropriate prime power.
"""
from itertools import product
from collections import Counter
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
P=(2,3,5,7)
S=(1,2,3,4,5,6,8,9,10,12,18,20,24)
def v(n,p):
    assert n>0
    a=0
    while n%p==0:
        n//=p
        a+=1
    return a
def tau(n):
    t=1
    p=2
    while p*p<=n:
        a=v(n,p)
        n//=p**a
        t*=a+1
        p+=1
    return t*(1+(n>1))
def d(k,z):
    return prod(p**v(k+x,p) for p,x in zip(P,z)) * (k//prod(p**v(k,p) for p in P))
def patterns():
    for j in (16,56,120):
        for a in range({16:4,56:7,120:7}[j],{16:9,56:14,120:15}[j]):
            for x3,x5,x7 in product((0,18,72,9,63),(0,20,15,5,30) if j==120 else (0,20,15,5),(0,42) if j==56 else (0,)):
                z=(2**a-j,x3,x5,x7)
                if 2*tau(d(j,z))<=j+2:
                    yield j,z
def finite():
    cases=list(patterns())
    counts=Counter(j for j,z in cases)
    assert counts=={16:100,56:180,120:135}
    signatures=set()
    for j,z in cases:
        sig=tuple(d(k,z) for k in S+(j,))
        assert all(g%k==0 for k,g in zip(S+(j,),sig))
        signatures.add((j,sig))
        for k in range(1,121):
            assert 2*tau(d(k,z))<=k+2,(j,z,k)
    assert len(signatures)==415
    assert all((4*tau(d(k,(8,0,0,0)))>k+2)==(k in S+(120,)) for k in range(1,121))
    print(counts,len(signatures),'distinct signatures')
    sets=[sorted({z[i] for _,z in cases}) for i in range(4)]
    code='#include <algorithm>\n#include <cstdio>\nint main(){\n'
    code+='int p[]={2,3,5,7}, sizes[]={'+','.join(str(len(s)) for s in sets)+'};\n'
    code+='int z[4][32]={'+','.join('{'+','.join(map(str,s))+'}' for s in sets)+'};\n'
    code+=r"""
    for(int k=121;k<(1<<25);++k){
        long long f=k,t=1;
        for(int i=0;i<4;++i){
            int m=1;
            if(f%p[i]==0){
                while(f%p[i]==0) f/=p[i];
                for(int j=0;j<sizes[i];++j){
                    int x=k+z[i][j],w=1;
                    while(x%p[i]==0){x/=p[i];++w;}
                    m=std::max(m,w);
                }
            }
            t*=m;
        }
        if((__int128)16*t*t*f>(long long)(k+2)*(k+2))
            printf("%d %lld %lld\n",k,t,f);
    }
}
"""
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'bound.cpp'
        exe=Path(tmp)/'bound'
        src.write_text(code)
        subprocess.run(['g++','-O3','-std=c++17',src,'-o',exe],check=True)
        exceptions=[tuple(map(int,row.split())) for row in subprocess.check_output([exe],text=True).splitlines()]
    print('k, product bound, remaining factor:',exceptions)
    assert exceptions==[(144,45,1),(180,54,1),(720,252,1)]
    assert all(2*t*tau(f)<=k+2 for k,t,f in exceptions)
    print('All finite checks passed.')
if __name__=='__main__':
    finite()
