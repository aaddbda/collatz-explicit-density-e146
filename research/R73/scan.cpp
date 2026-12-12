// Complete integer orbit scan. Compile with g++ -std=c++20 -O3 -march=native -fopenmp.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int stride=32;
int k,n,lo,hi,base,sm;
U h,P,scale,cap;
alignas(64) U table[41][27][stride],rho[27];
U pow3(int d){U x=1;while(d--)x*=3;return x;}
void suffix(int j,int s,U z){
 if(j==n){
   int r=z%base;
   for(int a=0;a<s;a++)r=(r+(r%2)*base)/2;
   rho[r]+=U(base)<<(sm-s);
   return;
 }
 for(int a=1;a<=sm-s-n+j+1;a++)suffix(j+1,s+a,(z<<a)+pow3(j));
}
// For x + 3^k b the same prefix remains integral and its endpoint shifts by 2^e b.
void visit(U x,U y,int left,int d,U den,U * __restrict__ acc){
 if(y%3==0)return;
 int a=(y%3==1)?2:1;
 if(left==1 && d+a<lo)a+=2*((lo-d-a+1)/2);
 for(;a<=hi-d-left+1;a+=2){
   int e=d+a;
   U z=(y<<a)/3;
   if(x>cap && ((x-cap)<<e)>z*den)continue;
   if(left>1)visit(x,z,left-1,e,den*3,acc);
   else{
     const U* row=table[e][z%base];
     #pragma omp simd
     for(int b=0;b<stride;b++)acc[b]+=row[b];
   }
 }
}
int main(int argc,char**argv){
 if(argc!=6)return 1;
 k=atoi(argv[1]);n=atoi(argv[2]);lo=atoi(argv[3]);hi=atoi(argv[4]);cap=atoi(argv[5]);
 assert(k>=2 && k<=16 && n>=1 && n<=3 && hi<=40 && hi>=lo && lo>=k && cap>0);
 sm=2*n+5;base=pow3(n);h=pow3(k);P=h/3*base;scale=U(1)<<(hi+sm);
 // omit h from the accumulator; each lift has a common factor h/scale.
 assert(W(h)<<hi < W(1)<<64);
 assert(W(hi-lo+1)*base*(1ULL<<sm)*(1+((W(cap)<<hi)/h))*(1ULL<<(hi-lo)) < (W(1)<<64));
 suffix(0,0,0);
 for(int e=lo;e<=hi;e++)for(int y=0;y<base;y++)for(int b=0;b<base;b++){
    U v=rho[(y+(U(b)<<e))%base];if(2*v>=(1ULL<<sm))table[e][y][b]=v<<(hi-e);
 }
 vector<U> data(P),w(P);
 #pragma omp parallel for schedule(dynamic,128)
 for(int i=0;i<int(h/3);i++){
    alignas(64) U acc[stride]={};
    U x=3*i+1;
    visit(x,x,k,0,3,acc);
    for(int b=0;b<base;b++)data[i+(h/3)*b]=acc[b];
 }
 // Orbit index x=3i+1 obeys i'=64i+28. Split permutation into chunks.
 constexpr int step=65536;
 vector<U> start;U t=0;
 for(U i=0;i<P;i++){if(i%step==0)start.push_back(t);t=(64*t+28)%P;}
 assert(t==0);
 #pragma omp parallel for
 for(int j=0;j<(int)start.size();j++){
    U v=start[j];
    for(U i=U(j)*step;i<min(P,U(j+1)*step);i++){w[i]=data[v];v=(64*v+28)%P;}
 }
 U zeros=0,run=0,best=0,at=0;
 W total=0;
 for(U i=0;i<P;i++){
   total+=w[i];if(w[i])run=0;else{zeros++;run++;if(run>best){best=run;at=i+1-run;}}
 }
 if(zeros<P){for(U i=0;!w[i];i++)run++;if(run>best){best=run;at=P-run+(find_if(w.begin(),w.end(),[](U a){return a;})-w.begin());}}
 long double factor=(long double)h/scale;
 cout<<setprecision(12)<<k<<','<<n<<','<<lo<<','<<hi<<','<<cap<<','<<P<<','<<zeros<<','<<best<<','<<at<<','<<factor*total/P;
 for(int q:{1,10,100,500,900,990}){
   auto it=data.begin()+q*P/1000;
   nth_element(data.begin(),it,data.end());cout<<','<<factor*(*it);
 }
 vector<int> lens={1,2,4,8,16,32,64,256,1024,4096};
 vector<W> mins(lens.size());
 vector<U> pos(lens.size());
 #pragma omp parallel for
 for(int j=0;j<(int)lens.size();j++){
   U L=lens[j]; if(L>P)continue;
   W s=0;for(U i=0;i<L;i++)s+=w[i];mins[j]=s;
   for(U i=1;i<P;i++){
     s-=w[i-1];s+=w[(i+L-1<P)?i+L-1:i+L-1-P];
     if(s<mins[j]){mins[j]=s;pos[j]=i;}
   }
 }
 for(int j=0;j<(int)lens.size();j++){
  if(lens[j]>int(P))cout<<",,";
  else cout<<','<<factor*mins[j]/lens[j]<<','<<pos[j];
 }
 cout<<endl;
}
