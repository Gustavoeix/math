#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;using u=uint64_t;using w=__uint128_t;
u powm(u a,u b,u p){u x=1;for(;b;b>>=1,a=w(a)*a%p)if(b&1)x=w(x)*a%p;return x;}
vector<int> primes;vector<vector<bool>> residue(200);
bool prime(u p){for(u q:primes){if(q*q>p)return true;if(p%q==0)return false;}return true;}
vector<u> factors(u x){vector<u> f;for(u q:primes){if(q*q>x)break;if(x%q==0){f.push_back(q);do{x/=q;}while(x%q==0);}}if(x>1)f.push_back(x);return f;}
int main(){vector<bool> sieve(1000001,true);for(int i=2;i<=1000000;i++)if(sieve[i]){primes.push_back(i);if(i<=1000)for(int j=i*i;j<=1000000;j+=i)sieve[j]=false;}
for(int q:primes){if(q>=200)break;residue[q].assign(q,false);for(int i=1;i<q;i++)residue[q][i*i%q]=true;}
// x= +/- p must be 1 mod 8 and a nonzero square mod each q.
vector<u> roots{1};u M=8;
for(int q:primes){if(q==2)continue;if(q>23)break;vector<u> next;for(u a:roots)for(int t=0;t<q;t++)if(residue[q][(a+M*t)%q])next.push_back(a+M*t);M*=q;roots.swap(next);}
sort(roots.begin(),roots.end());cerr<<"wheel "<<M<<" residues "<<roots.size()<<"\n";
ofstream csv("wheel_exceptions.csv");csv<<"p,r,t,a,b,c\n";
u candidates[3]={},prime_count[3]={},tested[3]={};u lo=1000000000ULL,hi=1000000000000ULL;
for(int sign:{1,-1})for(u block=lo/M;block<=hi/M;block++){for(u a:roots){u p=block*M+(sign==1?a:M-a);if(p<=lo||p>=hi)continue;int bin=p<10000000000ULL?0:p<100000000000ULL?1:2;int cap=bin==0?37:bin==1?61:109;tested[bin]++;bool ok=true;for(int q:primes){if(q<=23)continue;if(q>cap)break;u v=p%q;if(sign==-1&&v)v=q-v;if(!residue[q][v]){ok=false;break;}}if(!ok)continue;candidates[bin]++;if(!prime(p))continue;prime_count[bin]++;
 u r=0;for(u q:primes){if(powm(q,(p-1)/2,p)==p-1){r=q;break;}}assert(r>u(cap));u A=r*(r*r-1)/4,c=(r*r+1)/2;auto f=factors(p-1);bool found=false;for(u t=1;t<=(p-1)/c;t++){u z=w(A)*t%p*t%p;bool good=true;for(u q:f)if(powm(z,(p-1)/q,p)==1){good=false;break;}if(good){u x=t*r,y=t*(r*r-1)/2,z=t*c;assert(w(x)*x+w(y)*y==w(z)*z&&z<p);csv<<p<<','<<r<<','<<t<<','<<x<<','<<y<<','<<z<<'\n';found=true;break;}}assert(found);
}}
for(int i=0;i<3;i++)cout<<i<<" "<<tested[i]<<" "<<candidates[i]<<" "<<prime_count[i]<<"\n";
}
