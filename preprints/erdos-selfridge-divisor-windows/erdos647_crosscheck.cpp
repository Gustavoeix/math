// g++ -O3 -std=c++17 erdos647_crosscheck.cpp -o check
// Run ./check 4 or ./check 6. Outputs n requiring further checking.
#include<bits/stdc++.h>
using namespace std;
using ll=long long;
int main(int argc,char**argv){
 if(argc!=2)return 1;
 int b=atoi(argv[1]);
 if(b!=4 && b!=6)return 1;
 const ll N=b==4?1000000000000000LL:10000000000000LL;
 const int L=8000000;
 vector<int> sp(L+1),tc(L+1,1),pr;
 for(int i=2;i<=L;i++){
  if(!sp[i]){
   if(i<800)pr.push_back(i);
   for(int j=i;j<=L;j+=i)if(!sp[j])sp[j]=i;
  }
  int t=i,e=1;
  do{t/=sp[i];e++;}while(t%sp[i]==0);
  tc[i]=e*tc[t];
 }
 int mx=0,last=0;
 for(int n=2;n<L;n++){
  mx=max(mx,n-1+tc[n-1]);
  if(mx<=n+b)last=n;
 }
 cerr<<"last "<<last<<endl;
 ll Q=1;
 vector<ll> R{0};
 for(int p:{3,2,5,7,2,3,2,13,11,17,23}){
  vector<ll> nxt;
  for(ll a:R)for(ll x=a;x<p*Q;x+=Q){
   bool ok=true;
   for(int j=1;j<=80;j++){
    ll g=gcd(x-j,p*Q);
    if(g<2800&&2*tc[g]>j+b){ok=false;break;}
   }
   if(ok)nxt.push_back(x);
  }
  R.swap(nxt);Q*=p;
 }
 cerr<<R.size()<<" classes mod "<<Q<<endl;
 ll total=0,fail=0;
 auto examine=[&](ll n){
  total++;
  for(int k=1;k<=128;k++){
   ll z=n-k;int t=1;
   for(int p:pr){
    if(z%p==0){
     int e=1;while(z%p==0){z/=p;e++;}
     t*=e;
     if((z==1?t:2*t)>k+b)return;
    }
   }
  }
  cout<<n<<endl;fail++;
 };
 for(ll r:R){
  ll start=(L+Q-1-r)/Q;
  for(;r+Q*start<=10000000000LL;start++)examine(r+Q*start);
  // Indices along each progression. One block has 32 positions.
  vector<pair<ll,vector<unsigned>>> masks;
  int g[81],t[81];
  for(int j=1;j<=80;j++){g[j]=gcd(r-j,Q);t[j]=g[j]<=99999?tc[g[j]]:0;}
  for(int p:pr){
   if(Q%p==0 || p>311)continue;
   vector<unsigned> keep(p,~0U);
   for(int j=1;j<=80;j++){
    if((ll)p*g[j]>99999 || 4*t[j]<=j+b)continue;
    int i=0;
    while((r+i*Q-j)%p)i++;
    for(int h=0;h<32;h++)keep[(i+2*p-h)%p]&=~(1U<<h);
   }
   masks.emplace_back(p,move(keep));
  }
  ll end=(N-r)/Q;
  for(ll u=start;u<=end;u+=32){
   unsigned bits=~0U;
   for(auto &it:masks){
    bits &= it.second[u%it.first];
    if(!bits)break;
   }
   while(bits){
    int h=__builtin_ctz(bits);bits^=1U<<h;
    if(u+h<=end)examine(r+Q*(u+h));
   }
  }
 }
 cerr<<"examined "<<total<<" unresolved "<<fail<<endl;
}
