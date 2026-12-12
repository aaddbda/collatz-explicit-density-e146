// Exact sets of attainable exponent totals up to 63, no real-offset cutoff needed for k<=16.
// In a unit orbit x_i=c*4^i (mod 3^j), c=1 or 2, the legal first exponents are a+2h.
// Thus bits(x_i)=(prev(child_i)<<a) | (bits(x_{i+1})<<2), in reverse cyclic order.
#include <iostream>
#include <vector>
#include <cstdint>
#include <bit>
#include <cassert>
#include <algorithm>
#include <cstdlib>
using namespace std;
using U=uint64_t;
U pow3(int s){U b=1;while(s--)b*=3;return b;}
int N,sm;
vector<U> rho;
void suffix(int j,int s,U z){
 if(j==N){
   int r=z%rho.size();
   for(int i=0;i<s;i++)r=(r+(r%2)*rho.size())/2;
   rho[r]+=U(rho.size())<<(sm-s);return;
 }
 for(int a=1;a<=sm-s-N+j+1;a++)suffix(j+1,s+a,(z<<a)+pow3(j));
}
U modpow(U a,U n,U mod){U v=1;while(n){if(n&1)v=v*a%mod;a=a*a%mod;n>>=1;}return v;}
int main(int argc,char**argv){
 assert(argc==3);N=atoi(argv[1]);int K=atoi(argv[2]);
 assert(K<=16&&N<=5&&N+K<=18);
 sm=2*N+5;rho.resize(pow3(N));suffix(0,0,0);
 vector<U> v(rho.size());
 for(U i=0;i<v.size();i++)v[i]=2*rho[i]>=(1ULL<<sm);
 for(int k=1;k<=K;k++){
   U P=v.size(),M=3*P;
   bool last=k==K;
   vector<U> next(last?P:M);
   constexpr int step=4096;
   for(int c=1;c<=(last?1:2);c++){
     int a=3-c;
     // inverse of 4 modulo M
     U inv=(M%4==1?3*M+1:M+1)/4;
     assert(4*inv%M==1);
     #pragma omp parallel for schedule(dynamic,16)
     for(int i=0;i<int(P);i+=step){
       U end=min(P,U(i+step));
       U x=c*modpow(4,end+31,M)%M, bits=0;
       for(int j=int(end+31);j>=i;j--){
         U y=((x<<a)-1)/3;
         bits=(v[y%P]<<a)|(bits<<2);
         if(j<int(end))next[last?x/3:x]=bits;
         x=x*inv%M;
       }
     }
   }
   v.swap(next);
   if(k<8)continue;
   int lo=bit_width(M*3-1);
   vector<U> cycle(P);
   #pragma omp parallel for schedule(dynamic,16)
   for(int i=0;i<int(P);i+=step){
     U x=modpow(64,i,3*M)*4%(3*M);
     for(U j=i;j<min(P,U(i+step));j++){
        U t=(x-1)/3;
        cycle[j]=v[last?t/3:t];
        x=x*64%(3*M);
     }
   }
   for(int low:{lo,2*k}){
    int worst=0;
    for(U w:cycle)worst=max(worst,int(countr_zero(w&(~0ULL<<low))));
    for(int extra:{2,3,4,5,6,8}){
      int top=2*k+extra;if(top<low)continue;
      U mask=(1ULL<<(top+1))-(1ULL<<low);
      int zero=0,longest=0,len=0,first=0,at=0;
      for(int i=0;i<int(P);i++){
        if(cycle[i]&mask)len=0;
        else {zero++;len++;if(len>longest){longest=len;at=i+1-len;}}
      }
      while(first<int(P)&&!(cycle[first]&mask))first++;
      if(first+len>longest && first<int(P)){longest=first+len;at=int(P)-len;}
      cout<<k<<','<<N<<','<<low<<','<<top<<','<<P<<','<<zero<<','<<longest<<','<<at<<','<<worst<<'\n';
    }
    if(lo==2*k)break;
   }
   cout.flush();
 }
}
