// Shared exact invariant computation from a Kunz vector k[1..m-1] (exact integers).
#pragma once
#include <vector>
#include <algorithm>
using namespace std;
struct Inv {
  int m,q,rho,c,e,n,pq,D,Sigma,aq,absL,slack; long long W,W0;
  int a1,a2,a3;
  bool ok;
};
inline bool kunz_valid(const vector<int>&k){
  int m=k.size(); // k[0] unused, indices 1..m-1
  for(int i=1;i<m;i++) for(int j=i;j<m;j++){
    int s=i+j;
    if(s<m){ if(k[i]+k[j]<k[s]) return false; }
    else if(s>m){ if(k[i]+k[j]+1<k[s-m]) return false; }
  }
  return true;
}
inline long long slack_of(const vector<int>&k, Inv* out=nullptr){
  int m=k.size();
  static vector<int> w; static vector<char> S, dec;
  w.assign(m,0);
  for(int r=1;r<m;r++) w[r]=k[r]*m+r;
  int maxw=0; for(int r=0;r<m;r++) maxw=max(maxw,w[r]);
  int c=maxw-m+1;
  int q=(c+m-1)/m; int rho=q*m-c;
  int lim=c+m+2;
  S.assign(lim+1,0);
  for(int x=0;x<=lim;x++){ int r=x%m; if(x>=w[r]) S[x]=1; }
  dec.assign(lim+1,0);
  for(int a=1;a<=lim;a++) if(S[a]) for(int b=a;b<=lim-a;b++) if(S[b]) dec[a+b]=1;
  int e=1,n=1; // m itself
  vector<int> alpha(q+1,0); alpha[0]=1;
  int pq=0;
  for(int r=1;r<m;r++){
    int x=w[r];
    int lev=(x+rho)/m;
    int isP=!dec[x];
    if(isP){ e++; n++; } // x<c always? w[r] <= maxw = c+m-1; could be >= c: then primitive top
    if(isP && x>=c) pq++;
    if(lev>=1 && lev<=q-1) alpha[lev]++;
    else if(lev==q && !isP) alpha[q]++;
  }
  // correct n: subtract primitives at level q (x>=c)
  n = e - pq;
  // note: primitives with x>=c are counted in e and then removed from n
  int Sigma=0,D=0;
  for(int j=1;j<=q-1;j++) Sigma+=alpha[j];
  for(int j=1;j<=q-2;j++) D+=(q-1-j)*alpha[j];
  int g=0; for(int r=1;r<m;r++) g+=k[r];
  int absL=c-g;
  long long W=(long long)e*absL-c;
  long long W0=(long long)n*absL-(long long)q*(1+Sigma+alpha[q])+rho;
  long long slack=(long long)e*D+(long long)q*(n-1)+rho-(long long)q*alpha[q];
  if(out){ out->m=m;out->q=q;out->rho=rho;out->c=c;out->e=e;out->n=n;out->pq=pq;out->D=D;out->Sigma=Sigma;out->aq=alpha[q];out->absL=absL;out->slack=(int)slack;out->W=W;out->W0=W0;out->a1=alpha[1];out->a2=alpha[2];out->a3=alpha[3];out->ok=(absL==q+Sigma+D && m==1+Sigma+alpha[q]+pq); }
  return slack;
}
