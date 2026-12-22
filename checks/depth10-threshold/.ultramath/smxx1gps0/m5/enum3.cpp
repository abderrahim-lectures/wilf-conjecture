// Independent exact Kunz enumerator: minima of W0-rho, W0, W0-rho+nLp
// split concentrated / non-concentrated, multiplicity m<=M, q in [Qmin,Qmax].
#include <bits/stdc++.h>
using namespace std;
int Qmin,Qmax;
struct Row {
  long long cnt=0, cnt_conc=0;
  long long minW0r_non=LLONG_MAX, minW0_non=LLONG_MAX, minShift_non=LLONG_MAX;
  long long minW0r_conc=LLONG_MAX, minW0_conc=LLONG_MAX, minShift_conc=LLONG_MAX;
  int mW0r_non=0,rhoW0r_non=0,mW0_non=0,rhoW0_non=0;
  int mW0r_conc=0,rhoW0r_conc=0;
};
void run_m(int M, map<pair<int,int>,Row>& tab){
  vector<int> x(M,0);
  function<void(int)> rec=[&](int i){
    if(i==M){
      int q=0; for(int r=1;r<M;r++) q=max(q,x[r]);
      if(q<Qmin||q>Qmax) return;
      int imax=0; for(int r=1;r<M;r++) if(x[r]==q) imax=max(imax,r);
      int rho=M-1-imax; int c=q*M-rho;
      vector<int> w(M); for(int r=1;r<M;r++) w[r]=r+M*x[r];
      // decomposable Apery elements: sums w_j+w_l = w_r
      vector<char> inX(c+M+1,0); for(int r=1;r<M;r++) inX[w[r]]=1;
      vector<char> dec(M,0);
      for(int j=1;j<M;j++) for(int l=j;l<M;l++){
        int s=w[j]+w[l];
        if(s<=c+M && inX[s]){ int rr=s%M; if(rr>0 && w[rr]==s) dec[rr]=1; }
      }
      vector<int> P; P.push_back(M);
      for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
      int n=0,pq=0; long long Lp=0; vector<int> pj(q+1,0);
      for(int pp:P){ if(pp<c){ n++; int lvl=(pp+rho)/M; if(lvl>=1&&lvl<=q) {pj[lvl]++; } } else pq++; }
      if(n<1) return;
      for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
      long long genus=0; for(int r=1;r<M;r++) genus+=(w[r]-r)/M;
      long long L=c-genus;
      long long W0r=1LL*n*L-1LL*q*(M-pq);
      long long W0=W0r+rho;
      long long shift=W0r+1LL*n*Lp;
      auto &s=tab[{q,n}]; s.cnt++;
      if(Lp==0){ s.cnt_conc++;
        if(W0r<s.minW0r_conc){s.minW0r_conc=W0r;s.mW0r_conc=M;s.rhoW0r_conc=rho;}
        s.minW0_conc=min(s.minW0_conc,W0); s.minShift_conc=min(s.minShift_conc,shift);
      } else {
        if(W0r<s.minW0r_non){s.minW0r_non=W0r;s.mW0r_non=M;s.rhoW0r_non=rho;}
        if(W0<s.minW0_non){s.minW0_non=W0;s.mW0_non=M;s.rhoW0_non=rho;}
        s.minShift_non=min(s.minShift_non,shift);
      }
      return;
    }
    for(int v=1;v<=Qmax;v++){
      x[i]=v; bool ok=true;
      for(int a=1;a<=i/2;a++) if(x[a]+x[i-a]<v){ok=false;break;}
      if(ok) for(int a=1;a<=i;a++) if(a+i>=M && x[a]+x[i]+1<x[a+i-M]){ok=false;break;}
      if(ok) rec(i+1);
    }
    x[i]=0;
  };
  rec(1);
}
int main(int argc,char**argv){
  int Mmax=atoi(argv[1]); Qmin=atoi(argv[2]); Qmax=atoi(argv[3]);
  map<pair<int,int>,Row> tab;
  for(int M=2;M<=Mmax;M++) run_m(M,tab);
  cout<<"# exact Kunz enumeration m<= "<<Mmax<<", q="<<Qmin<<".."<<Qmax<<"\n";
  for(auto &it:tab){ auto [q,n]=it.first; auto &s=it.second;
    cout<<"ROW q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" cnt_conc="<<s.cnt_conc
        <<" non: W0r="<<s.minW0r_non<<" W0="<<s.minW0_non<<" shift="<<s.minShift_non
        <<" (m="<<s.mW0r_non<<",rho="<<s.rhoW0r_non<<")"
        <<" conc: W0r="<<s.minW0r_conc<<" W0="<<s.minW0_conc<<" shift="<<s.minShift_conc<<" (m="<<s.mW0r_conc<<")\n";
  }
}
