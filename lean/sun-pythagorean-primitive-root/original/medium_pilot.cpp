#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdlib>
#include "medium_coeffs.h"
using namespace std;
using U=uint64_t; using Wide=__uint128_t;
constexpr U LOW=2000000, MAXN=1000000000, BLOCK=1<<20;
U modpow(U a,U b,U p){U x=1;for(;b;b>>=1,a=a*a%p)if(b&1)x=x*a%p;return x;}
int main(int argc,char**argv){
 U N=argc>1?stoull(argv[1]):MAXN; assert(LOW<N&&N<=MAXN);
 vector<bool> prime(31624,true);prime[0]=prime[1]=false;
 vector<U> ps;for(U i=2;i<prime.size();++i)if(prime[i]){ps.push_back(i);if(i*i<prime.size())for(U j=i*i;j<prime.size();j+=i)prime[j]=false;}
 // Exact QR tables for small prime bases. Quadratic reciprocity, not a probabilistic test.
 vector<vector<uint8_t>> qr;
 for(U q:ps){ if(q>127)break; qr.emplace_back(q,0); for(U x=1;x<q;++x)qr.back()[x*x%q]=1; }
 auto leg=[&](size_t i,U p){U q=ps[i];if(q==2)return p%8==1||p%8==7;bool v=qr[i][p%q];return (q%4==3&&p%4==3)?!v:v;};
 U total=0,covered=0,explicit_count=0,maxscale=0,maxr=0,rsmall=0,large_r=0,actual_sieve=0;
 ofstream out("medium_exceptions.csv");out<<"p,a,b,c,scale,least_nonresidue\n";
 for(U low=LOW+1;low<=N;low+=2*BLOCK){U high=min(N,low+2*BLOCK-2); if(high%2==0)--high;if(high<low)break;
  vector<uint8_t> mark((high-low)/2+1,1);
  for(U q:ps){if(q==2)continue;if(q*q>high)break;U first=max(q*q,((low+q-1)/q)*q);if(first%2==0)first+=q;for(U j=first;j<=high;j+=2*q)mark[(j-low)/2]=0;}
  for(U i=0;i<mark.size();++i)if(mark[i]){U p=low+2*i;total++;
   U r=0;for(size_t j=0;j<qr.size();++j)if(!leg(j,p)){r=ps[j];break;}
   if(!r){for(U q:ps)if(q>127&&modpow(q,(p-1)/2,p)==p-1){r=q;break;}}
   assert(r>0);maxr=max(maxr,r);if(r<=11)rsmall++;else large_r++;
   U a,b,c;if(r==2){if(modpow(30,(p-1)/2,p)==p-1){a=5;b=12;c=13;}else{a=8;b=15;c=17;}}else{a=r;b=(r*r-1)/2;c=(r*r+1)/2;}
   U H=(p-1)/c;assert(H>0);size_t k=0;while(k+1<sizeof(coeffs)/sizeof(coeffs[0])&&p>=coeffs[k+1].min_p)++k;
   // Worst-case coefficient is not necessarily monotone a priori: test every j<=k (all possible numbers of distinct odd factors).
   bool pass=true;for(size_t j=0;j<=k;++j){auto x=coeffs[j];if(Wide(H)*H*x.d*x.d<=Wide(p)*x.n*x.n){pass=false;break;}}
   if(pass){covered++;continue;}
   vector<U> f;U v=p-1;for(U q:ps){if(q*q>v)break;if(v%q==0){f.push_back(q);while(v%q==0)v/=q;}}if(v>1)f.push_back(v);
   // Try the exact order test, no numerical approximation.
   U t=1;for(;t<=H;++t){bool ok=true;U A=(a*b/2)%p;U z=A*(t*t%p)%p;for(U q:f)if(modpow(z,(p-1)/q,p)==1){ok=false;break;}if(ok)break;}
   assert(t<=H);a*=t;b*=t;c*=t;assert(a>0&&b>0&&c<p&&a*a+b*b==c*c&&(a*b)%2==0);U A=(a*b/2)%p;for(U q:f)assert(modpow(A,(p-1)/q,p)!=1);
   out<<p<<','<<a<<','<<b<<','<<c<<','<<t<<','<<r<<'\n';explicit_count++;maxscale=max(maxscale,t);
  }
 }
 assert(covered+explicit_count==total);
 ofstream report("medium_pilot.json");report<<"{\n\"lower_exclusive\": "<<LOW<<",\n\"bound\": "<<N<<",\n\"primes\": "<<total<<",\n\"covered_by_sieve\": "<<covered<<",\n\"exact_witnesses\": "<<explicit_count<<",\n\"r_at_most_11\": "<<rsmall<<",\n\"r_above_11\": "<<large_r<<",\n\"max_least_nonresidue\": "<<maxr<<",\n\"max_scale_for_exceptions\": "<<maxscale<<"\n}\n";
 cout<<"primes "<<total<<" sieve "<<covered<<" exact "<<explicit_count<<" rmax "<<maxr<<endl;
}
