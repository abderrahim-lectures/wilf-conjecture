#include <bits/stdc++.h>
using namespace std; using ll=long long;
int main(int argc,char**argv){
  // h=5, x=70/42=5/3, Delta={0,1,20,400,8000} (k=4? we need small m)
  // use h=5, a=5,b=3,ap=8,bp=5, Delta k=2 => [0,1,20]? d=20: m=(3+5)(5*20+1)-3*5*20=8*101-300=508; check
  // Better use known h=5,k=2 from earlier: m=10008 with Delta [0,1,20,400]? d=400: m=8*(5*400+1)-15*400=16008-6000=10008 yes
  int h=5; vector<int> Delta={0,1,20,400};
  int d=400;
  int m=10008;
  // gbase=(a+ap)(h*d+1)-a*bp*d =13*(2001)-5*5*400=26013-10000=16013
  int gbase=16013;
  vector<int> Gamma; for(int dd:Delta) Gamma.push_back(gbase+dd);
  // old conductor c=h*maxGamma+1-m
  int c=h*(*max_element(Gamma.begin(),Gamma.end()))+1-m;
  cout<<"m="<<m<<" c="<<c<<" Gamma:"; for(int g:Gamma) cout<<" "<<g; cout<<"\n";
  int N=c+m+5;
  int bestW0=INT_MAX,bestg=-1,bestq=0,bestn=0; vector<int> bestprof; int neg=0,cntg=0;
  int lo=2*m-(c%m), hi=3*m; // rho = q*m-c with old q; for old c, rho=c? compute q=ceil(c/m)
  int q0=(c+m-1)/m; int rho0=q0*m-c;
  int I2lo=2*m-rho0, I2hi=3*m-rho0;
  for(int g=I2lo; g<I2hi; g++){
    if(g<=m) continue;
    // compute isS up to N with gens Gamma + g, m
    vector<int> gens=Gamma; gens.push_back(g);
    vector<char> isS(N+1,0); isS[0]=1;
    for(int x=1;x<=N;x++){
      if(x>=c){ isS[x]=1; continue; } // S' contains old S hence all >=c
      bool ok=false;
      for(int gen:gens){ if(gen<=x && isS[x-gen]){ok=true;break;} }
      if(!ok && m<=x && isS[x-m]) ok=true;
      isS[x]=ok;
    }
    // Apéry
    vector<int> ap(m,-1);
    for(int x=0;x<=N;x++) if(isS[x]){ int r=x%m; if(ap[r]<0) ap[r]=x; }
    bool all=true; for(int r=0;r<m;r++) if(ap[r]<0){all=false;break;} if(!all) continue;
    int maxap=*max_element(ap.begin(),ap.end()); int cc=maxap-m+1; int qq=(cc+m-1)/m; int rho=qq*m-cc;
    // primitives among gens: check if decomposable in S'
    // also possible primitive from ap not in gens? If S'=<gens>, minimal generators subset gens; check all gens
    vector<int> P;
    for(int gen:gens){
      // gen decomposable iff exists a in 1..gen-1 with isS[a] and isS[gen-a] and a,gen-a>0
      bool dec=false;
      for(int g0:gens){ if(g0<gen && isS[gen-g0]){dec=true;break;} }
      if(m<gen && isS[gen-m]) dec=true;
      if(!dec) P.push_back(gen);
    }
    // m itself primitive; add m if not in P? gens lacks m, add m
    P.push_back(m);
    sort(P.begin(),P.end()); P.erase(unique(P.begin(),P.end()),P.end());
    int n=0; vector<int> prof(qq+1,0);
    for(int pp:P) if(pp<cc){ int j=(pp+rho)/m; if(j>=1&&j<=qq) prof[j]++; n++; }
    // compute alpha and W0
    vector<ll> alpha(qq+1,0);
    for(int x=0;x<=N;x++) if(isS[x] && x<=maxap){ /* not needed; use ap */ }
    for(int r=0;r<m;r++){ int j=(ap[r]+rho)/m; if(j>=0&&j<=qq) alpha[j]++; }
    // p_q primitives count among P >= cc
    int pq=0; for(int pp:P) if(pp>=cc) pq++;
    ll dq=m-pq; ll L=0; for(int i=0;i<qq;i++) L+=(ll)(qq-i)*alpha[i];
    ll W0=(ll)n*L-(ll)qq*dq+rho;
    // support check {1,2}
    bool supp12=true; for(int j=3;j<=qq-1;j++) if(prof[j]) supp12=false;
    if(!supp12) continue;
    cntg++;
    if(W0<bestW0){ bestW0=(int)W0; bestg=g; bestq=qq; bestn=n; bestprof=prof; }
    if(W0<0){ neg++; if(neg<=5) cout<<"NEG g="<<g<<" q="<<qq<<" n="<<n<<" rho="<<rho<<" W0="<<W0<<"\n"; }
  }
  cout<<"support12 candidates="<<cntg<<" neg="<<neg<<" bestW0="<<bestW0<<" at g="<<bestg<<" q="<<bestq<<" n="<<bestn<<" prof:";
  for(size_t i=0;i<bestprof.size();i++) cout<<bestprof[i]<<":"; cout<<"\n";
}
