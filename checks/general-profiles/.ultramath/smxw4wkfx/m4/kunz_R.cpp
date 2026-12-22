#include <bits/stdc++.h>
using namespace std;
using i64=long long;
int M,Q; int k[64]; long long cnt=0;
i64 minRrho=LLONG_MAX; string exRrho;
i64 minGord[20]; string exGord[20];
i64 comb(int n,int r){ if(r<0||r>n) return 0; r=min(r,n-r); i64 z=1; for(int i=1;i<=r;i++) z=z*(n-r+i)/i; return z; }
i64 Phi(int q,int n){ return (i64)n*n - comb(n+q-2,q-1); }
void eval(){
  int mx=0; for(int i=1;i<M;i++) mx=max(mx,k[i]); if(mx!=Q) return; cnt++;
  vector<i64> w(M); w[0]=0; for(int i=1;i<M;i++) w[i]=(i64)i+(i64)M*k[i];
  int istar=0; for(int i=1;i<M;i++) if(k[i]==Q) istar=i;
  int rho=M-1-istar; i64 c=(i64)Q*M-rho;
  vector<int> lvl(M); lvl[0]=0; for(int i=1;i<M;i++) lvl[i]=k[i]+((i+rho>=M)?1:0);
  vector<char> dec(M,0);
  for(int i=1;i<M;i++) for(int a=1;a<M;a++){int b=(i-a)%M; if(b<0)b+=M; if(!b) continue; if(w[a]+w[b]==w[i]){dec[i]=1;break;}}
  int n=1; int pq=0; int C=0,aq=0;
  for(int i=1;i<M;i++){
    if(lvl[i]<=Q-1){ C++; if(!dec[i]) n++; }
    else { if(dec[i]) aq++; else pq++; }
  }
  // p_{q-1}=0?
  int ptop=0; for(int i=1;i<M;i++) if(!dec[i] && lvl[i]==Q-1) ptop++;
  i64 L=Q; for(int i=1;i<M;i++) if(lvl[i]<Q) L+=Q-lvl[i];
  i64 dq=M-pq; i64 W0=(i64)n*L-(i64)Q*dq+rho;
  i64 Bord=comb(n+Q-3,Q-1);
  i64 R=(i64)(n-1)*C-(i64)Q*aq+Bord;
  if(ptop==0){
    if(R+rho<minRrho){ minRrho=R+rho; stringstream ss; ss<<"q="<<Q<<" m="<<M<<" rho="<<rho<<" n="<<n<<" C="<<C<<" aq="<<aq<<" R="<<R<<" R+rho="<<(R+rho)<<" W0="<<W0<<" k="; for(int i=1;i<M;i++) ss<<k[i]<<","; exRrho=ss.str(); }
  }
  i64 gord=W0-Phi(Q,n);
  if(n<20 && gord<minGord[n]){ minGord[n]=gord; stringstream ss; ss<<"m="<<M<<" rho="<<rho<<" n="<<n<<" W0="<<W0<<" Phi="<<Phi(Q,n)<<" G="<<gord<<" R="<<R<<" k="; for(int i=1;i<M;i++) ss<<k[i]<<","; exGord[n]=ss.str(); }
}
void rec(int pos){
  if(pos==M){ eval(); return; }
  for(int v=1;v<=Q;v++){
    k[pos]=v; bool ok=true;
    for(int a=1;a<pos&&ok;a++){ int b=pos-a; if(b>=1&&b<pos&&k[pos]>k[a]+k[b]) ok=false; b=pos+M-a; if(b>=1&&b<pos&&k[pos]>k[a]+k[b]+1) ok=false; }
    for(int j=1;j<M&&ok;j++){ int s=pos+j; if(s>M){ int t=s-M; if(t&&k[t]>k[pos]+k[j]+1) ok=false; } }
    if(!ok) continue; rec(pos+1);
  }
}
int main(int argc,char**argv){ M=atoi(argv[1]); Q=atoi(argv[2]); for(int i=0;i<20;i++) minGord[i]=LLONG_MAX; rec(1); cout<<"m="<<M<<" q="<<Q<<" count="<<cnt<<"\n"; cout<<"min(R+rho) p_top=0: "<<minRrho<<" ["<<exRrho<<"]\n"; for(int n=1;n<=min(Q,19);n++) if(minGord[n]!=LLONG_MAX) cout<<" n="<<n<<" minG="<<minGord[n]<<" ["<<exGord[n]<<"]\n"; }
