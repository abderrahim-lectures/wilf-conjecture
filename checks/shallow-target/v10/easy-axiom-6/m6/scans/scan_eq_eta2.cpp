#include <bits/stdc++.h>
using namespace std;
int m,Q;
vector<int> k;
long long nsg=0,cand=0,hits=0;
vector<string> out;
int s_decomp, e_gen, cS, ellS, gS;
vector<char> isU, isR;

void process(){
  nsg++;
  vector<int> w(m+1); for(int r=1;r<=m;r++) w[r]=k[r]*m+r;
  fill(isR.begin(),isR.end(),0);
  for(int a=1;a<m;a++){
    int wa=w[a];
    for(int b=a;b<m;b++){
      int sum=wa+w[b];
      int r=sum%m;
      if(r!=0 && w[r]==sum) isR[r]=1;
    }
  }
  int s=0; for(int r=1;r<m;r++) if(isR[r]) s++;
  e_gen=m-s;
  if(e_gen>=m) return;
  long long g=0; for(int r=1;r<m;r++) g+=k[r];
  int M=0; for(int r=1;r<m;r++) M=max(M,w[r]);
  cS=M-m+1;
  int q=(cS+m-1)/m;
  int rho=q*m-cS;
  ellS=cS-(int)g;
  long long H2=(long long)(e_gen+1)*(ellS+2)-2LL*cS;
  if(H2!=2) return;
  cand++;
  fill(isU.begin(),isU.end(),0);
  for(int r=1;r<m;r++) if(k[r]==1) isU[r]=1;
  bool hit=false; string desc;
  for(int a=1;a<m && !hit;a++){
    for(int d=1;a+d<m && !hit;d++){
      int red=0;
      for(int x=0;x<m;x++){
        bool nm=false;
        if(x<a){ if(isU[a-x] || (a+d-x<m && isU[a+d-x])) nm=true; }
        else if(x>a && x<a+d){ if(isU[a+d-x]) nm=true; }
        if(nm) red++;
      }
      if(red>s){ hit=true; desc="B a="+to_string(a)+" d="+to_string(d)+" red="+to_string(red); }
    }
  }
  if(!hit){
    for(int a=1;a<m && !hit;a++){
      bool ok=true;
      for(int r=1;r<=a;r++) if(k[r]==1){ok=false;break;}
      if(!ok) continue;
      int red=0;
      for(int r=1;r<=a;r++) if(k[r]==2) red++;
      for(int r=a+1;r<m;r++) if(k[r]==1) red++;
      if(red>s){ hit=true; desc="A a="+to_string(a)+" red="+to_string(red); }
    }
  }
  if(hit){
    hits++;
    if(out.size()<200){
      stringstream ss; ss<<"m="<<m<<" k=["; for(int r=0;r<=m;r++){if(r)ss<<",";ss<<(r==0?0:k[r]);}
      ss<<"] e="<<e_gen<<" s="<<s<<" ell="<<ellS<<" c="<<cS<<" q="<<q<<" "<<desc;
      out.push_back(ss.str());
    }
  }
}

void bt(int t){
  if(t==m){ process(); return; }
  for(int v=1;v<=Q;v++){
    k[t]=v;
    bool ok=true;
    for(int a=1;a<t;a++){
      int b=(t-a)%m;
      if(b==0 || b>=t) continue;
      int carry=(a+b>=m)?1:0;
      if(k[t] > k[a]+k[b]+carry){ok=false;break;}
    }
    if(ok){
      for(int b=1;b<=t;b++){
        int r=(t+b)%m;
        if(r==0 || r>=t) continue;
        int carry=(t+b>=m)?1:0;
        if(k[r] > k[t]+k[b]+carry){ok=false;break;}
      }
    }
    if(ok) bt(t+1);
  }
  k[t]=0;
}

int main(int argc,char**argv){
  m=atoi(argv[1]); Q=atoi(argv[2]);
  k.assign(m+1,0); isU.assign(m+1,0); isR.assign(m+1,0);
  bt(1);
  cerr<<"m="<<m<<" Q="<<Q<<" nsg="<<nsg<<" H2cand="<<cand<<" hits="<<hits<<"\n";
  for(auto &x:out) cout<<x<<"\n";
  return 0;
}
