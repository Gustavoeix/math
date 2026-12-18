"""Verificação exata dos primeiros mínimos de Erdős 647.
Requisitos: Python 3, SymPy e g++ com __int128. Execute sem argumentos.
O código C++ usa Fermat apenas para rejeição. A etapa final conta divisores.
"""
from sympy import divisor_count as tau, isprime, primerange
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
cpp=r"""
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
ll X,lo; int h;

bool fermat(ll x){
 ll a=2,b=1;
 for(ll k=x-1;k;k/=2){
 if(k%2)b=(__int128)b*a%x;
 a=(__int128)a*a%x;
 }
 return b==1;
}

vector<int>P;
bool ok[180][1024];
void visit(ll b,ll M,int i){
 if(M>X){
   if(2520*b<=lo)return;
   for(;i<P.size();i++)if(!ok[i][b%P[i]])return;
   for(int j:{1,2,3,4,6,12}) if(j<=h&&!fermat(2520*b/j-1))return;
   cout<<2520*b<<'\n';return;
 }
 int p=P[i];
 for(ll a=b,r=b%p,dr=M%p;a<=X&&a<b+p*M;a+=M,r+=dr){
 if(r>=p)r-=p;
 if(ok[i][r])visit(a,M*p,i+1);
 }
}
int main(int argc,char**argv){
 h=atoi(argv[1]);lo=atoll(argv[2]);X=atoll(argv[3])/2520;
ios::sync_with_stdio(false);
for(int p=11;p<1024;p+=2){
 bool prime=true;
 for(int i=2;i*i<=p;i++)if(p%i==0)prime=false;
 if(!prime)continue;
 int i=P.size();P.push_back(p);
 for(int r=0;r<p;r++){
 ok[i][r]=true;
 for(int k:{1,2,3,4,5,6,8,9,10,12})if(k<=h&&(2520*r-k)%p==0)ok[i][r]=false;
 }}
 visit(0,1,0);
}
"""
# Se d|n-k e n-k>d², então tau(n-k)>=2*tau(d).
D=1
for p in [2,2,3,2,3,5,7]:
    for r in range(1,p):
        assert any(2*tau(gcd(D*r-k,D*p))>k+2 and gcd(D*r-k,D*p)**2+k<100000 for k in range(1,7))
    D*=p
assert D==2520
for k in (1,2,3,4,5,6,8,9,10,12):
    assert D%k==0 and 4*tau(k)>k+2
    assert (k*1023)**2+k<200000000
    assert all(gcd(k,p)==1 for p in primerange(11,1024))
# A partir de 100000, n/ j - 1 é primo para cada j listado.
for j in [1,2,3,4,6,12]:
    assert (D//j)**2%j==0 and 3*tau(j)>j+2 if j!=1 else D%4==0
# j=1: n-1 é 3 mod 4, portanto não é quadrado.
record=0
def test(n):
    global record
    for k in range(1,n):
        if tau(n-k)>k+2:
            if k-1>record:
                record=k-1
                print('até H =',record,'mínimo =',n,flush=True)
            return
    raise RuntimeError(('Solução completa',n))
for n in range(25,100000):
    test(n)
assert record>=5
for n in range(100800,200000001,D):
    if all(isprime(n//j-1) for j in (1,2,3,4,6)):
        test(n)
with TemporaryDirectory() as folder:
    src=Path(folder)/'sieve.cpp'
    exe=Path(folder)/'sieve'
    src.write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',src,'-o',exe],check=True)
    for h,lo,hi in [(6,200000000,10**9),(10,10**9,10**14),(12,10**14,10**16)]:
        assert record>=h-1
        data=subprocess.check_output([exe,str(h),str(lo),str(hi)])
        for n in sorted(map(int,data.split())):
            if all(isprime(n//j-1) for j in (1,2,3,4,6,12) if j<=h):
                test(n)
        print('Intervalo concluído até',hi,flush=True)
from sympy import primerange
P=list(primerange(2,250))
def max_tau(X):
 best=0;y=X
 def dfs(x,i,cap,b):
  nonlocal best,y
  if b>best or (b==best and x<y):best,y=b,x
  for e in range(1,cap+1):
   x*=P[i]
   if x>X:break
   dfs(x,i+1,e,b*(e+1))
 dfs(1,0,X.bit_length(),1)
 return best,y
for X in (125*10**20,10**23,10**24,10**30):
 print(X,max_tau(X))
from sympy import primerange
P=list(primerange(2,200))
def inv(t):
 best=2**(t-1)
 def f(x,i,cap,b):
  nonlocal best
  if b>=t:
   best=min(x,best);return
  for e in range(1,cap+1):
   x*=P[i]
   if x>=best:break
   f(x,i+1,e,b*(e+1))
 f(1,0,t,1)
 return best
for H in (12,168,1000,10000,100000,1000000): print("H, limite de certificação:",H,inv(H+4)+H)
