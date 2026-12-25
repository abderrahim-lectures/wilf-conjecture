#include <bits/stdc++.h>
using namespace std;
int m,Q;
vector<int> k;
long long nsg=0,h2lt=0,h2eq=0,maxredviol=0,hit_eq=0;
vector<string> out;
vector<char> isU,isR;
void process(){
  nsg++;
  vector<int> w(m+1); for(int r=1;r<=m;r++) w[r]=k[r]*m+r;
  fill(isR.begin(),isR.end(),0);
  for(int a=1;a<m;a++){
    int wa=w[a];
    for(int b=a;b<m;b++){
      int sum=wa+w[b]; int r=sum%m;
      if(r!=0 && w[r]==sum) isR[r]=1;
    }
  }
  int s=0; for(int r=1;r<m;r++) if(isR[r]) s++;
  int e=m-s; if(e>=m) return;
  long long g=0; for(int r=1;r<m;r++) g+=k[r];
  int M=0; for(int r=1;r<m;r++) M=max(M,w[r]);
  int c=M-m+1; int q=(c+m-1)/m; int rho=q*m-c;
  int ell=c-(int)g;
  long long H2=(long long)(e+1)*(ell+2)-2LL*c;
  if(H2>2) return;
  if(H2<2) h2lt++; else h2eq++;
  fill(isU.begin(),isU.end(),0);
  for(int r=1;r<m;r++) if(k[r]==1) isU[r]=1;
  int bestred=0,besta=0,bestd=0,besttype=0;
  // case B
  for(int a=1;a<m;a++){
    for(int d=1;a+d<m;d++){
      int red=0;
      for(int x=0;x<m;x++){
        bool nm=false;
        if(x<a){ if(isU[a-x] || (a+d-x<m && isU[a+d-x])) nm=true; }
        else if(x>a && x<a+d){ if(isU[a+d-x]) nm=true; }
        if(nm) red++;
      }
      if(red>bestred){bestred=red;besta=a;bestd=d;besttype=2;}
    }
  }
  // case A
  for(int a=1;a<m;a++){
    bool ok=true; for(int r=1;r<=a;r++) if(k[r]==1){ok=false;break;}
    if(!ok) continue;
    int red=0; for(int r=1;r<=a;r++) if(k[r]==2) red++;
    for(int r=a+1;r<m;r++) if(k[r]==1) red++;
    if(red>bestred){bestred=red;besta=a;bestd=0;besttype=1;}
  }
  if(bestred>s){
    if(H2<2){
      maxredviol++;
      if(out.size()<100){stringstream ss;ss<<"H<2 VIOL m="<<m<<" k=[";for(int r=1;r<=m-1;r++){if(r>1)ss<<",";ss<<k[r];}ss<<"] e="<<e<<" s="<<s<<" ell="<<ell<<" c="<<c<<" q="<<q<<" H2="<<H2<<" bestred="<<bestred<<" type="<<besttype<<" a="<<besta<<" d="<<bestd;out.push_back(ss.str());}
    } else {
      hit_eq++;
      if(out.size()<200){stringstream ss;ss<<"EQ m="<<m<<" k=[";for(int r=1;r<=m-1;r++){if(r>1)ss<<",";ss<<k[r];}ss<<"] e="<<e<<" s="<<s<<" ell="<<ell<<" c="<<c<<" q="<<q<<" H2="<<H2<<" bestred="<<bestred<<" type="<<besttype<<" a="<<besta<<" d="<<bestd;out.push_back(ss.str());}
    }
  }
}
void bt(int t){
  if(t==m){ process(); return; }
  for(int v=1;v<=Q;v++){
    k[t]=v; bool ok=true;
    for(int a=1;a<t;a++){int b=(t-a)%m; if(b==0||b>=t)continue; int carry=(a+b>=m); if(k[t]>k[a]+k[b]+carry){ok=false;break;}}
    if(ok) for(int b=1;b<=t;b++){int r=(t+b)%m; if(r==0||r>=t)continue; int carry=(t+b>=m); if(k[r]>k[t]+k[b]+carry){ok=false;break;}}
    if(ok) bt(t+1);
  }
  k[t]=0;
}
int main(int argc,char**argv){
  m=atoi(argv[1]);Q=atoi(argv[2]);
  k.assign(m+1,0);isU.assign(m+1,0);isR.assign(m+1,0);
  bt(1);
  cerr<<"m="<<m<<" Q="<<Q<<" nsg="<<nsg<<" H2lt="<<h2lt<<" H2eq="<<h2eq<<" viol="<<maxredviol<<" eqhits="<<hit_eq<<"\n";
  for(auto&s:out) cout<<s<<"\n";
}
