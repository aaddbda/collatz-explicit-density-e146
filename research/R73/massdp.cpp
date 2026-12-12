// Independent truncated polynomial recurrence. Exact coefficients, normalized at output.
#include <algorithm>
#include <cassert>
#include <bit>
#include <iostream>
#include <iomanip>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int N=2,K=14,D=3*K,sm=2*N+5,base=9;
struct Poly{U c[D+1];};
U power(U a,U n,U m){U t=1;for(;n;n>>=1,a=a*a%m)if(n&1)t=t*a%m;return t;}
int main(){
 vector<Poly> prev(base);
 // Prepend to second letter, independently from scan.cpp.
 for(int a=1;a<sm;a++)for(int b=1;b<=sm-a;b++)
   prev[(power(5,a,9)*(1+3*power(5,b,9)))%9].c[0]+=9ULL<<(sm-a-b);
 for(auto& p:prev)if(2*p.c[0]<(1ULL<<sm))p.c[0]=0;
 cout<<"k,lo,hi,period,mean,median,p01,p99,min1,idx1,min2,idx2,min64,idx64,min1024,idx1024\n"<<setprecision(13);
 for(int k=1;k<=K;k++){
   U P=prev.size(),M=3*P;
   int high=D-(K-k);
   vector<Poly> next;
   if(k<K)next.resize(M);
   vector<U> mass(P);
   int lo=bit_width(3*M-1);
   for(int c=1;c<=(k<K?2:1);c++){
    int a=3-c;
    U inv=(M%4==1?3*M+1:M+1)/4;
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<int(P);i+=1024){
      int end=min(i+1024,int(P));
      U x=c*power(4,end+21,M)%M;
      Poly w{};
      for(int j=end+21;j>=i;--j){
        const auto &p=prev[(((x<<a)-1)/3)%P];
        for(int d=high;d>=k;--d){
          U v=(d>=a?p.c[d-a]:0)+(d>=2?w.c[d-2]:0);
          assert(d<a || v>=p.c[d-a]); w.c[d]=v;
        }
        if(j<end){
          if(k<K)next[x]=w;
          if(c==1&&k>=8){
            W z=0;
            for(int d=lo;d<=3*k;d++)z+=W(w.c[d])<<(3*k-d);
            assert(z<(W(1)<<64));mass[x/3]=z;
          }
        }
        x=x*inv%M;
      }
    }
   }
   prev.swap(next);
   if(k<8)continue;
   vector<U> v(P);
   U t=0; W sum=0;
   for(auto &z:v){z=mass[t];sum+=z;t=(64*t+28)%P;}
   long double f=(long double)(M/base)/(1ULL<<(3*k+sm));
   cout<<k<<','<<lo<<','<<3*k<<','<<P<<','<<f*sum/P;
   for(int q:{50,1,99}){
      auto it=mass.begin()+q*P/100;
      nth_element(mass.begin(),it,mass.end());cout<<','<<f*(*it);
   }
   for(int l:{1,2,64,1024}){
     W s=0;for(int i=0;i<l;i++)s+=v[i];
     W best=s;U at=0;
     for(U j=1;j<P;j++){s-=v[j-1];s+=v[(j+l-1)%P];if(s<best){best=s;at=j;}}
     cout<<','<<f*best/l<<','<<at;
   }
   cout<<endl;
 }
}
