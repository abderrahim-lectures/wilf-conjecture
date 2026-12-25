#include <bits/stdc++.h>
using namespace std;
int m,Q;
vector<int> k;
long long nsg=0,hlt=0,heq=0,viol=0,eqhit=0;
vector<string> out;
vector<char> isR;
vector<int> qv;
long long g,c; int s,e,ell;
bool closure_ok(){
  for(int a=0;a<m;a++) if(qv[a]>0){
    for(int b=0;b<m;b++) if(b!=a){
      int ind=(a<b)?1:0;
      int rhs=qv[a]-k[(a-b+m)%m]-ind;
      if(qv[b]<rhs) return false;
    }
  }
  return true;
}
int red_count(){
  int red=0;
  for(int x=0;x<m;x++){
    bool nm=false;
    for(int y=0;y<m;y++) if(y!=x){
      int thr=k[(y-x+m)%m]+((y<x)?1:0);
      if(qv[y]-qv[x]==thr){nm=true;break;}
    }
    if(nm) red++;
  }
  return red;
}
void test_current(long long H){
  if(!closure_ok()) return;
  int red=red_count();
  if(red>s){
    if(H<2){viol++; if(out.size()<50){stringstream ss;ss<<"H<2 VIOL eta3 m="<<m<<" k=[";for(int i=1;i<m;i++){if(i>1)ss<<",";ss<<k[i];}ss<<"] qv=[";for(int i=0;i<m;i++){if(i)ss<<",";ss<<qv[i];}ss<<"] red="<<red<<" s="<<s<<" H="<<H;out.push_back(ss.str());}}
    else if(H==2){eqhit++; if(out.size()<100){stringstream ss;ss<<"EQ eta3 m="<<m<<" k=[";for(int i=1;i<m;i++){if(i>1)ss<<",";ss<<k[i];}ss<<"] qv=[";for(int i=0;i<m;i++){if(i)ss<<",";ss<<qv[i];}ss<<"] red="<<red<<" s="<<s<<" H="<<H;out.push_back(ss.str());}}
  }
}
void process(){
  nsg++;
  vector<int> w(m+1); for(int r=1;r<=m;r++) w[r]=k[r]*m+r;
  fill(isR.begin(),isR.end(),0);
  for(int a=1;a<m;a++){int wa=w[a];for(int b=a;b<m;b++){int sum=wa+w[b];int r=sum%m;if(r!=0&&w[r]==sum)isR[r]=1;}}
  s=0; for(int r=1;r<m;r++) if(isR[r]) s++;
  e=m-s; if(e>=m) return;
  g=0; for(int r=1;r<m;r++) g+=k[r];
  int M=0; for(int r=1;r<m;r++) M=max(M,w[r]);
  c=M-m+1; int q=(c+m-1)/m; int rho=q*m-c; ell=c-g;
  long long H3=(long long)(e+1)*(ell+3)-2*c;
  if(H3>2) return;
  if(H3<2) hlt++; else heq++;
  fill(qv.begin(),qv.end(),0);
  // partitions of 3 among positions 1..m-1
  // (1,1,1)
  for(int a=1;a<m;a++) for(int b=a+1;b<m;b++) for(int d=b+1;d<m;d++){
    qv[a]=qv[b]=qv[d]=1; test_current(H3); qv[a]=qv[b]=qv[d]=0;
  }
  // (2,1): value2 at a, value1 at b
  for(int a=1;a<m;a++) for(int b=1;b<m;b++) if(b!=a){
    qv[a]=2; qv[b]=1; test_current(H3); qv[a]=0; qv[b]=0;
  }
  // (3)
  for(int a=1;a<m;a++){ qv[a]=3; test_current(H3); qv[a]=0; }
}
void bt(int t){
  if(t==m){process();return;}
  for(int v=1;v<=Q;v++){
    k[t]=v; bool ok=true;
    for(int a=1;a<t;a++){int b=(t-a)%m;if(b==0||b>=t)continue;int carry=(a+b>=m);if(k[t]>k[a]+k[b]+carry){ok=false;break;}}
    if(ok)for(int b=1;b<=t;b++){int r=(t+b)%m;if(r==0||r>=t)continue;int carry=(t+b>=m);if(k[r]>k[t]+k[b]+carry){ok=false;break;}}
    if(ok) bt(t+1);
  }
  k[t]=0;
}
int main(int argc,char**argv){
  m=atoi(argv[1]);Q=atoi(argv[2]);
  k.assign(m+1,0);isR.assign(m+1,0);qv.assign(m,0);
  bt(1);
  cerr<<"m="<<m<<" Q="<<Q<<" nsg="<<nsg<<" H3lt="<<hlt<<" H3eq="<<heq<<" viol="<<viol<<" eqhits="<<eqhit<<"\n";
  for(auto&x:out) cout<<x<<"\n";
}
