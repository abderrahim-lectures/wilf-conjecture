#include <bits/stdc++.h>
using namespace std;
using i64=long long;
using i128=__int128_t;
int M,Q;
int k[64];
long long cnt=0;
i64 minOrd[64], minConc[64];
string exOrd[64], exConc[64];
i64 comb(int n,int r){ if(r<0||r>n) return 0; r=min(r,n-r); i64 z=1; for(int i=1;i<=r;i++) z=z*(n-r+i)/i; return z; }
i64 Phi(int q,int n){ return (i64)n*n - comb(n+q-2,q-1); }
void eval(){
  int mxall=0; for(int i=1;i<M;i++) mxall=max(mxall,k[i]);
  if(mxall!=Q) return;
  cnt++;
  vector<i64> w(M); w[0]=0; for(int i=1;i<M;i++) w[i]=(i64)i+(i64)M*k[i];
  int istar=0; for(int i=1;i<M;i++) if(k[i]==Q) istar=i;
  int rho=M-1-istar;
  i64 c=(i64)Q*M-rho;
  vector<int> lvl(M); lvl[0]=0; for(int i=1;i<M;i++) lvl[i]=k[i]+((i+rho>=M)?1:0);
  vector<char> dec(M,0);
  for(int i=1;i<M;i++){
    for(int a=1;a<M;a++){
      int b=(i-a)%M; if(b<0)b+=M; if(b==0) continue;
      if(w[a]+w[b]==w[i]){dec[i]=1;break;}
    }
  }
  int n=1, pq=0, C=0, aq=0;
  for(int i=1;i<M;i++){
    if(lvl[i]<=Q-1){
      C++;
      if(!dec[i]) n++;
    } else { // lvl==Q
      if(dec[i]) aq++; else pq++;
    }
  }
  i64 L=Q; for(int i=1;i<M;i++) if(lvl[i]<Q) L += Q-lvl[i];
  i64 dq=M-pq;
  i64 W0=(i64)n*L-(i64)Q*dq+rho;
  i64 ph=Phi(Q,n);
  i64 gord=W0-ph, gconc=gord-rho;
  if(gord<minOrd[n]){ minOrd[n]=gord; stringstream ss; ss<<"m="<<M<<" rho="<<rho<<" n="<<n<<" pq="<<pq<<" L="<<L<<" aq="<<aq<<" W0="<<W0<<" Phi="<<ph<<" G="<<gord<<" Gconc="<<gconc<<" k="; for(int i=1;i<M;i++) ss<<k[i]<<","; exOrd[n]=ss.str(); }
  if(gconc<minConc[n]){ minConc[n]=gconc; stringstream ss; ss<<"m="<<M<<" rho="<<rho<<" n="<<n<<" pq="<<pq<<" L="<<L<<" aq="<<aq<<" W0="<<W0<<" Phi="<<ph<<" G="<<gord<<" Gconc="<<gconc<<" k="; for(int i=1;i<M;i++) ss<<k[i]<<","; exConc[n]=ss.str(); }
}
bool okInc(int r){
  if(k[r]>=Q) return false;
  k[r]++;
  // check all constraints involving k[r]
  for(int i=1;i<M;i++){
    int j=(r-i)%M; if(j<0)j+=M; if(j==0) continue;
    int s=i+j, eps=(s>=M)?1:0, t=s%M; if(t && k[t] > k[i]+k[j]+eps){ k[r]--; return false; }
  }
  // constraints where r on RHS were satisfied before increasing RHS; only need k[r] <= k_i+k_j+eps checked above for all i,j summing to r; but loop above with i arbitrary covers pairs (i,j) sum r. duplicates fine.
  k[r]--; return true;
}
void rec(int pos){
  if(pos==M){
    eval();
    return;
  }
  for(int v=1;v<=Q;v++){
    k[pos]=v;
    bool ok=true;
    // constraints with pos as LHS (sum = pos or pos+m), both indices < pos
    for(int a=1;a<pos && ok;a++){
      int b=pos-a;
      if(b>=1 && b<pos){ if(k[pos] > k[a]+k[b]) ok=false; }
      b=pos+M-a;
      if(b>=1 && b<pos){ if(k[pos] > k[a]+k[b]+1) ok=false; }
    }
    // constraints with pos as RHS: pos + j > M, t=pos+j-M < pos
    for(int j=1;j<M && ok;j++){
      int s=pos+j;
      if(s>M){ int t=s-M; if(t && k[t] > k[pos]+k[j]+1) ok=false; }
    }
    if(!ok) continue;
    rec(pos+1);
  }
}
int main(int argc,char**argv){
  M=atoi(argv[1]); Q=atoi(argv[2]);
  for(int i=0;i<64;i++){minOrd[i]=LLONG_MAX;minConc[i]=LLONG_MAX;}
  rec(1);
  cout<<"m="<<M<<" q="<<Q<<" count="<<cnt<<"\n";
  for(int n=1;n<=Q;n++) if(minOrd[n]!=LLONG_MAX){
    cout<<" n="<<n<<" minGord="<<minOrd[n]<<" ["<<exOrd[n]<<"]\n";
    cout<<"      minGconc="<<minConc[n]<<" ["<<exConc[n]<<"]\n";
  }
}
