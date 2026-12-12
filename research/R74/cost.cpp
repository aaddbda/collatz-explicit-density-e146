// R74: exact hitting costs. Store only unit residues for the recurrence.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr int D=36;
using Poly=array<uint32_t,D>;
constexpr int goals[]={13,9,7,6,5,4,3};
using Hits=array<uint8_t,size(goals)>;
U po(U x,int n,U m){U z=1;for(;n;n>>=1,x=x*x%m)if(n&1)z=z*x%m;return z;}
int id(int x){assert(x%3);return 2*(x/3)+(x%3-1);}
int main(int argc,char** argv){
 assert(argc==3);int N=atoi(argv[1]),K=atoi(argv[2]);assert(N>=1&&N<=5&&K>=8&&K+N<=17);
 int B=po(3,N,1UL<<30),s=2*N+5;
 vector<Poly> prev(B/3*2);
 auto law=[&](auto& self,int j,int z,int e)->void{
   if(!j){prev[id(z)][0]+=1u<<(s-e);return;}
   for(int a=1;a<=s-e-j+1;a++)self(self,j-1,(1+3*z)*po((B+1)/2,a,B)%B,e+a);
 };
 law(law,N,0,0);
 for(auto& p:prev)if(2*B*p[0]<(1<<s))p[0]=0;
 cout<<"N,k,lo,hi,period,r,L,cost,index,miss,sqrt_miss,hist_from_lo_to_hi_plus_miss\n";
 for(int k=1,P=B;k<=K;k++,P*=3){
  int M=3*P,lo=bit_width(unsigned(3*M-1)),hi=3*k,top=2*K;
  vector<Poly> next(k<K?2*P:0);vector<Hits> hits(k>=8?P:0);
  U inv=(M%4==1?3*M+1:M+1)/4;
  for(int c=1;c<=(k<K?2:1);c++){
   int a=3-c;
   #pragma omp parallel for schedule(dynamic,4)
   for(int start=0;start<P;start+=1024){
    int end=min(P,start+1024);
    U x=c*po(4,end+top/2,M)%M;
    U w[D]={};
    for(int i=end+top/2;i>=start;--i){
     int y=(((x<<a)-1)/3)%P;
     const Poly* p=y%3?&prev[id(y)]:nullptr;
     // coefficients indexed by excess d=e-k, discard d>2K
     for(int d=top;d>=0;d--){
      w[d]=(p&&d>=a-1?(*p)[d-a+1]:0)+(d>=2?w[d-2]:0);
      assert(w[d]<=UINT32_MAX);
     }
     if(i<end){
      if(k<K){auto& u=next[id(x)];for(int d=0;d<=top;d++)u[d]=w[d];}
      if(k>=8&&c==1){
       auto& h=hits[x/3]; h.fill(hi+1);
       W z=0;unsigned j=0;
       for(int e=lo;e<=hi;e++){
        z=2*z+w[e-k];
        while(j<size(goals)&&z*M>=(W(1)<<(s+e-goals[j]))){h[j++]=e;}
        if(j==size(goals))break;
       }
      }
     }
     x=x*inv%M;
    }
   }
  }
  prev.swap(next);vector<Poly>().swap(next);
  if(k<8)continue;
  vector<Hits> v(P);U t=0;
  for(auto &h:v){h=hits[t];t=(64*t+28)%P;}
  assert(t==0);
  int cut=2*k;while((cut-2*k)*(cut-2*k)<2*k)cut++;
  string lines[7][4];int lens[]={1,2,8,64};
  #pragma omp parallel for collapse(2)
  for(int j=0;j<7;j++)for(int l=0;l<4;l++){
   int L=lens[l],hist[64]={},best=0,idx=-1,bad=0,q[128],a=0,b=0;
   for(int i=0;i<P+L-1;i++){
    int e=v[i%P][j];
    if(a<b&&q[a%128]<=i-L)a++;
    while(a<b&&v[q[(b-1)%128]%P][j]>=e)b--;
    q[b++%128]=i;
    if(i>=L-1){
     int m=v[q[a%128]%P][j];hist[m]++;bad+=m>cut;
     if(m>best)best=m,idx=i-L+1;
    }
   }
   string &r=lines[j][l];
   for(int u:{N,k,lo,hi,P,goals[j],L,best<=hi?best:-1,idx,hist[hi+1],bad})r+=to_string(u)+",";
   for(int e=lo;e<=hi+1;e++)r+=to_string(hist[e])+(e==hi+1?"\n":" ");
  }
  for(auto &row:lines)for(auto &r:row)cout<<r;
  cout.flush();cerr<<"N="<<N<<" k="<<k<<" threads="<<omp_get_max_threads()<<endl;
 }
}
