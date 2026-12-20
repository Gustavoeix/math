// g++ -std=c++17 -O3 erdos647_valleys.cpp -o valleys
#include <bits/stdc++.h>
using namespace std;
using I=long long;
const int K=96,LOW=10000000;
int B; I X;
vector<int> primes;
int tau(int x){int r=1;for(int p=2;p*p<=x;p++)if(x%p==0){int e=1;while(x%p==0)x/=p,e++;r*=e;}return r*(x>1?2:1);}
bool reject(I n){
 for(int j=1;j<=K;j++){
  I x=n-j;int t=1;
  for(int p:primes){
   if(x%p==0){int e=1;while(x%p==0)x/=p,e++;t*=e;}
   if(t*(x>1?2:1)>j+B)return true;
   if(x==1||I(p)*p>x)break;
  }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 B=atoi(argv[1]);X=stoll(argv[2]);
 if(B<2||B>15||X<LOW||X>100000000000000000LL)return 1;
 // Direct recurrence for the initial segment
 vector<int> divs(LOW+1),last(B+1),count(B+1);
 for(int i=1;i<LOW;i++)for(int j=i;j<LOW;j+=i)divs[j]++;
 int F=0;
 for(int n=2;n<LOW;n++){
  F=max(F-1,divs[n-1]-1);
  if(F<=B){last[F]=n;count[F]++;}
 }
 for(int i=0;i<=B;i++)cerr<<i<<" "<<last[i]<<" "<<count[i]<<endl;
 for(int p=2;p<1001;p++)if(tau(p)==2)primes.push_back(p);
 // Every marked offset has a witness d with d^2 < n-k.
 vector<I>A={0}; I M=1;
 for(int p:{2,2,2,3,3,5,7,11,13,17,19}){
  vector<I> next;
  for(I a:A)for(int j=0;j<p;j++){
   I n=a+j*M;bool keep=true;
   for(int k=1;k<=K;k++){
    int d=gcd(n-k,M*p);
    if(I(d)*d+K<LOW && 2*tau(d)>k+B){keep=false;break;}
   }
   if(keep)next.push_back(n);
  }
  M*=p;A.swap(next);
  if(M>=360360&&A.size()>5000)break;
 }
 cerr<<B<<" classes "<<A.size()<<" mod "<<M<<endl;
 // For n above 10^10, use a forbidden divisor d*p with p>19.
 I cut=10000000000LL;
 I lowcount=0,hi=0,rest=0;
 for(I a:A){
  I b=a;while(b<LOW)b+=M;
  for(;b<=min(X,cut);b+=M){
    lowcount++;if(!reject(b)){cout<<b<<'\n';rest++;}
  }
  if(b>X)continue;
  vector<int> g(K+1);
  for(int k=1;k<=K;k++)g[k]=gcd(a-k,M);
  vector<pair<int,vector<uint64_t>>> filters;
  for(int p:primes)if(p>19){
   vector<char> forbid(p);
   for(int k=1;k<=K;k++){
    I d=I(p)*g[k];
    if(d<=99999&&4*tau(g[k])>k+B)forbid[k%p]=1;
   }
   vector<uint64_t> masks(p);
   uint64_t z=0;
   for(int i=p+62;i>=0;i--){
    int r=(a+i*M)%p;
    z=(z<<1)|(!forbid[r]);
    if(i<p)masks[i]=z;
   }
   filters.emplace_back(p,move(masks));
  }
  for(I start=(b-a)/M;b<=X;b+=64*M,start+=64){
   uint64_t z=~uint64_t(0);
   for(auto &f:filters){
    z&=f.second[start%f.first];
    if(!z)break;
   }
   while(z){
    I n=b+M*__builtin_ctzll(z);z&=z-1;
    if(n<=X){hi++;if(!reject(n)){cout<<n<<'\n';rest++;}}
   }
  }
 }
 cerr<<"low "<<lowcount<<" hi "<<hi<<" unresolved "<<rest<<endl;
}
