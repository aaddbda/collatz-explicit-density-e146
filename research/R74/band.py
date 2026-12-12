from pathlib import Path
s=Path('cost.cpp').read_text()
s=s[:s.index(' cout<<"N,')]+''' cout<<"N,k,lo,hi,period,r,halfwidth,minL,index,miss,hit\\n";
'''+s[s.index(' for(int k=1,P'):];s=s.replace('vector<Hits> hits','vector<array<unsigned char,3>> hits').replace('vector<Hits> v','vector<array<unsigned char,3>> v')
s=s[:s.index('       auto& h')]+'''       auto& h=hits[x/3];
       int rad=0;while(rad*rad<2*k)rad++;
       for(int m=0;m<3;m++){
        int d=m==0?0:m==1?rad:k;
        int low=max(lo,2*k-d),up=2*k+(m==2?rad:d);
        W z=0;
        for(int e=low;e<=up;e++)z=2*z+w[e-k];
        unsigned j=0;
        while(j<size(goals)&&z*M>=(W(1)<<(s+up-goals[j])))j++;
        h[m]=j;
       }
'''+s[s.index('      }\n     }\n     x='):]
s=s[:s.index('  int cut=')]+'''  string lines[7][3];
  #pragma omp parallel for collapse(2)
  for(int j=0;j<7;j++)for(int m=0;m<3;m++){
    int first=-1,last=-1,best=0,idx=0,hit=0;
    for(int i=0;i<P;i++)if(v[i][m]>j){
      if(first<0)first=i;
      if(i-last-1>best)best=i-last-1,idx=last+1;
      last=i;hit++;
    }
    if(first>=0&&P-last-1+first>best)best=P-last-1+first,idx=(last+1)%P;
    int rad=0;while(rad*rad<2*k)rad++;
    int low=max(lo,m==0?2*k:m==1?2*k-rad:lo),up=m?2*k+rad:2*k;
    auto& r=lines[j][m];
    for(int u:{N,k,low,up,P,goals[j],m==0?0:m==1?rad:-1,hit?best+1:-1,idx,P-hit})r+=to_string(u)+",";
    r+=to_string(hit)+"\\n";
  }
'''+s[s.index('  for(auto &row'):]
Path('band.cpp').write_text(s)
