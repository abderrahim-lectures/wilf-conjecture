// Exact integer scanner for level-1-concentrated numerical semigroups.
// S = <m, m+Delta> U [c,infty), m=tau+rho, c=q*m-rho, tau=m-rho,
// Delta subset [1,tau-1], q>=4.  Exact integer arithmetic only.
// Fast invariant routine uses: for q>=4 and level q,
//   w[r]=min(dist[r], c+t_r), primitive iff dist[r] > c+t_r (strict);
//   nonprimitive (in H) otherwise.  This was proven and is cross-checked
//   against the direct primitivity loop by mode "control".
#include <bits/stdc++.h>
using namespace std;
static const long long INF=(1LL<<60);
struct Inv {
  bool ok;
  int m,q,rho,tau,c,A,pq;
  vector<int> alpha,p; // p only filled in slow routine (p1=A+1, pq)
  long long L,e,W,W0,Wf;
};
Inv compute_fast(int m, const vector<int>& Delta, int q, int rho) {
  int c=q*m-rho, tau=m-rho;
  vector<int> steps=Delta; sort(steps.begin(),steps.end()); steps.erase(unique(steps.begin(),steps.end()),steps.end());
  vector<long long> dist(m,INF); dist[0]=0;
  priority_queue<pair<long long,int>, vector<pair<long long,int>>, greater<>> pq;
  pq.push({0,0});
  while(!pq.empty()){
    auto [dv,r]=pq.top(); pq.pop(); if(dv!=dist[r]) continue;
    for(int d:steps){ int nr=r+d; if(nr>=m) nr-=m; long long nd=dv+m+d;
      if(nd<dist[nr]){dist[nr]=nd; pq.push({nd,nr});}
    }
  }
  vector<int> alpha(q+1,0); alpha[0]=1; int pqcnt=0; long long maxw=0;
  for(int r=1;r<m;r++){
    long long t=(r+rho)%m, tail=(long long)c+t;
    long long w=min(dist[r],tail);
    int j=(int)((w+rho)/m);
    if(j<0||j>q) return {false};
    if(j<q) alpha[j]++;
    else { if(dist[r]>tail) pqcnt++; else alpha[q]++; }
    maxw=max(maxw,w);
  }
  if(maxw!=(long long)c+m-1) return {false};
  int A=(int)steps.size();
  if(alpha[1]!=A) return {false};
  long long sa=0; for(int x:alpha) sa+=x;
  if(sa+pqcnt!=m) return {false};
  long long L=0; for(int i=0;i<q;i++) L+=(long long)(q-i)*alpha[i];
  long long e=(long long)A+1+pqcnt;
  long long W=e*L-c;
  long long W0=(long long)(A+1)*L-(long long)q*(m-pqcnt)+rho;
  long long Wf=(long long)(A+1)*L-c;
  Inv inv; inv.ok=true; inv.m=m; inv.q=q; inv.rho=rho; inv.tau=tau; inv.c=c; inv.A=A; inv.pq=pqcnt;
  inv.alpha=alpha; inv.L=L; inv.e=e; inv.W=W; inv.W0=W0; inv.Wf=Wf; return inv;
}
// Slow direct-from-definitions primitivity check (same convention as the
// accepted prior exhaustive_wneg_scan.cpp of smxy17cya/m6).
Inv compute_slow(int m, const vector<int>& Delta, int q, int rho) {
  int c=q*m-rho, tau=m-rho;
  vector<int> steps=Delta; sort(steps.begin(),steps.end()); steps.erase(unique(steps.begin(),steps.end()),steps.end());
  vector<long long> dist(m,INF); dist[0]=0;
  priority_queue<pair<long long,int>, vector<pair<long long,int>>, greater<>> pq; pq.push({0,0});
  while(!pq.empty()){ auto [dv,r]=pq.top();pq.pop(); if(dv!=dist[r])continue;
    for(int d:steps){int nr=r+d; if(nr>=m)nr-=m; long long nd=dv+m+d; if(nd<dist[nr]){dist[nr]=nd;pq.push({nd,nr});}}
  }
  vector<long long> w(m);
  for(int r=0;r<m;r++){ long long t=(r+rho)%m; w[r]=min(dist[r],(long long)c+t); }
  long long mx=*max_element(w.begin(),w.end());
  if(mx!=(long long)c+m-1) return {false};
  vector<long long> u(m); for(int r=0;r<m;r++) u[r]=(r==0?m:w[r]);
  auto is_prim=[&](long long x)->bool{
    for(int a=0;a<m;a++){ long long y=u[a]; if(y>=x) continue; long long z=x-y; if(z>=w[z%m]) return false; }
    return true;
  };
  vector<int> alpha(q+1,0), p(q+1,0); alpha[0]=1;
  for(int r=0;r<m;r++){ long long x=w[r]; if(x==0)continue; int j=(int)((x+rho)/m); bool prim=is_prim(x);
    if(j<q){ alpha[j]++; if(prim)p[j]++; }
    else if(j==q){ if(prim)p[q]++; else alpha[q]++; }
    else return {false};
  }
  p[1]+=1;
  for(int j=2;j<q;j++) if(p[j]!=0) return {false};
  int A=(int)steps.size();
  if(p[1]!=A+1) return {false};
  long long L=0; for(int i=0;i<q;i++) L+=(long long)(q-i)*alpha[i];
  int n=0; for(int j=1;j<q;j++) n+=p[j];
  int e=0; for(int j=1;j<=q;j++) e+=p[j];
  if((long long)accumulate(alpha.begin(),alpha.end(),0LL)+p[q]!=m) return {false};
  long long W=(long long)e*L-c;
  long long W0=(long long)n*L-(long long)q*(m-p[q])+rho;
  long long Wf=(long long)n*L-c;
  Inv inv; inv.ok=true; inv.m=m; inv.q=q; inv.rho=rho; inv.tau=tau; inv.c=c; inv.A=A; inv.pq=p[q];
  inv.alpha=alpha; inv.p=p; inv.L=L; inv.e=e; inv.W=W; inv.W0=W0; inv.Wf=Wf; return inv;
}
static uint64_t rng_state;
static uint64_t rnd(){ rng_state^=rng_state<<13; rng_state^=rng_state>>7; rng_state^=rng_state<<17; return rng_state; }
int main(int argc, char** argv){
  if(argc<2){ cerr<<"modes: control | box Tmax Rmax qmin qmax | a1 Mmax qmax | random trials seed | high Tmax Rmax\n"; return 1; }
  string mode=argv[1];
  if(mode=="control"){
    // (i) fast == slow on an exhaustive small box
    long long comp=0;
    for(int m=3;m<=10;m++) for(int tau=2;tau<=m-1;tau++){
      int rho=m-tau,T=tau-1;
      for(int mask=1;mask<(1<<T);mask++){
        vector<int> D; for(int i=0;i<T;i++) if(mask>>i&1) D.push_back(i+1);
        for(int q=4;q<=8;q++){
          Inv f=compute_fast(m,D,q,rho), s=compute_slow(m,D,q,rho);
          if(f.ok!=s.ok || (f.ok && (f.W!=s.W || f.W0!=s.W0 || f.L!=s.L || f.e!=s.e || f.alpha!=s.alpha || f.pq!=s.pq))){ cout<<"CONTROL MISMATCH\n"; return 1; }
          comp++;
        }
      }
    }
    // (ii) reproduce the three exact prior m6 scan totals with compute_fast
    long long s1=0,s2=0,s3=0,w1=0,w2=0,w3=0,e1=0,e2=0,e3=0,min1=LLONG_MAX,min2=LLONG_MAX,min3=LLONG_MAX;
    for(int m=3;m<=16;m++) for(int tau=2;tau<=m-1;tau++){ int rho=m-tau,T=tau-1;
      for(int mask=1;mask<(1<<T);mask++){ vector<int> D; for(int i=0;i<T;i++) if(mask>>i&1) D.push_back(i+1);
        for(int q=4;q<=10;q++){ auto inv=compute_fast(m,D,q,rho); if(!inv.ok)continue; s1++; if(inv.W<0)w1++; if(inv.W==0)e1++; min1=min(min1,inv.W);} } }
    for(int tau=2;tau<=8;tau++){ int T=tau-1;
      for(int mask=1;mask<(1<<T);mask++){ vector<int> D; for(int i=0;i<T;i++) if(mask>>i&1) D.push_back(i+1);
        for(int rho=0;rho<=120;rho++){ int m=tau+rho; for(int q=4;q<=8;q++){ auto inv=compute_fast(m,D,q,rho); if(!inv.ok)continue; s2++; if(inv.W<0)w2++; if(inv.W==0)e2++; min2=min(min2,inv.W);} } } }
    for(int m=3;m<=50;m++) for(int tau=2;tau<=m;tau++){ int rho=m-tau; for(int d=1;d<tau;d++){ vector<int> D={d};
      for(int q=4;q<=12;q++){ auto inv=compute_fast(m,D,q,rho); if(!inv.ok)continue; s3++; if(inv.W<0)w3++; if(inv.W==0)e3++; min3=min(min3,inv.W);} } }
    cout<<"CONTROL fast==slow cases="<<comp<<"\n";
    cout<<"PRIOR1 cases="<<s1<<" wneg="<<w1<<" weq="<<e1<<" minW="<<min1<<"\n";
    cout<<"PRIOR2 cases="<<s2<<" wneg="<<w2<<" weq="<<e2<<" minW="<<min2<<"\n";
    cout<<"PRIOR3 cases="<<s3<<" wneg="<<w3<<" weq="<<e3<<" minW="<<min3<<"\n";
    if(!(s1==6665&&w1==0&&e1==5&&min1==0)){cout<<"PRIOR1 MISMATCH\n";return 1;}
    if(!(s2==16086&&w2==0&&e2==7&&min2==0)){cout<<"PRIOR2 MISMATCH\n";return 1;}
    if(!(s3==152005&&w3==0&&e3==18&&min3==0)){cout<<"PRIOR3 MISMATCH\n";return 1;}
    cout<<"CONTROL OK\n"; return 0;
  }
  if(mode=="box"){
    int Tmax=atoi(argv[2]), Rmax=atoi(argv[3]), qmin=atoi(argv[4]), qmax=atoi(argv[5]);
    long long cases=0,wneg=0,weq=0; long long minW=LLONG_MAX, minPos=LLONG_MAX;
    for(int tau=2;tau<=Tmax;tau++){
      int T=tau-1;
      for(int mask=1;mask<(1<<T);mask++){
        vector<int> D; for(int i=0;i<T;i++) if(mask>>i&1) D.push_back(i+1);
        for(int rho=0;rho<=Rmax;rho++){ int m=tau+rho;
          for(int q=qmin;q<=qmax;q++){
            auto inv=compute_fast(m,D,q,rho); if(!inv.ok) continue;
            cases++; if(inv.W<0){wneg++; cout<<"WNEG tau="<<tau<<" rho="<<rho<<" q="<<q<<" m="<<m<<" W="<<inv.W<<"\n";}
            if(inv.W==0)weq++;
            minW=min(minW,inv.W);
            if(inv.W>0) minPos=min(minPos,inv.W);
          }
        }
      }
    }
    cout<<"BOX tau<="<<Tmax<<" rho<="<<Rmax<<" q="<<qmin<<".."<<qmax<<" cases="<<cases<<" wneg="<<wneg<<" weq="<<weq<<" minW="<<minW;
    if(minPos!=LLONG_MAX) cout<<" minPositiveW="<<minPos;
    cout<<"\n";
    return wneg==0?0:2;
  }
  if(mode=="a1"){
    int Mmax=atoi(argv[2]), qmax=atoi(argv[3]);
    long long cases=0,wneg=0,weq=0; long long minW=LLONG_MAX;
    for(int m=3;m<=Mmax;m++) for(int tau=2;tau<=m;tau++){ int rho=m-tau;
      for(int d=1;d<tau;d++){ vector<int> D={d};
        for(int q=4;q<=qmax;q++){
          auto inv=compute_fast(m,D,q,rho); if(!inv.ok) continue;
          cases++; if(inv.W<0)wneg++; if(inv.W==0)weq++; minW=min(minW,inv.W);
        }
      }
    }
    cout<<"A1 m<="<<Mmax<<" q=4.."<<qmax<<" cases="<<cases<<" wneg="<<wneg<<" weq="<<weq<<" minW="<<minW<<"\n";
    return wneg==0?0:2;
  }
  if(mode=="random"){
    long long trials=atoll(argv[2]); uint64_t seed=strtoull(argv[3],nullptr,10);
    rng_state=88172645463325252ULL ^ (seed*1234567891234567ULL);
    long long valid=0,wneg=0,wfneg=0,weq=0,denok=0;
    long long minW=LLONG_MAX,minWwf=LLONG_MAX;
    long long bestRnum=0,bestRden=1,bestRnumWf=0,bestRdenWf=1;
    for(long long it=0;it<trials;it++){
      int q=4+(int)(rnd()%5); // 4..8
      int mode_shape=(int)(rnd()%6);
      int tau;
      if(mode_shape<2) tau=5+(int)(rnd()%60);
      else if(mode_shape<4) tau=5+(int)(rnd()%300);
      else tau=5+(int)(rnd()%2000);
      int maxA=min(tau-2,(mode_shape<4?40:120));
      if(maxA<1) continue;
      int A=1+(int)(rnd()%maxA);
      if(A>tau-2) A=tau-2; if(A<1) continue;
      int rhomode=(int)(rnd()%4); int rho;
      if(rhomode==0) rho=0;
      else if(rhomode==1) rho=(int)(rnd()%(tau+5));
      else if(rhomode==2) rho=(int)(rnd()%200);
      else rho=(int)(rnd()%5000);
      int m=tau+rho;
      vector<int> D;
      int shape=(int)(rnd()%5);
      if(shape==0){ vector<int> pool(tau-2); iota(pool.begin(),pool.end(),1);
        for(int i=0;i<A;i++){int j=i+(int)(rnd()%(tau-2-i)); swap(pool[i],pool[j]); D.push_back(pool[i]);} }
      else if(shape==1){ int hi=tau-2,lo=max(1,hi-A+1),span=hi-lo+1;
        if(span<A){ for(int i=0;i<A;i++)D.push_back(1+i); }
        else { vector<int> pool(span); iota(pool.begin(),pool.end(),lo);
          for(int i=0;i<A;i++){int j=i+(int)(rnd()%(span-i)); swap(pool[i],pool[j]); D.push_back(pool[i]);} }
      }
      else if(shape==2){ int lo=1+(int)(rnd()%max(1,tau-2)); int hi=min(tau-2,lo+(int)(A*(1+(int)(rnd()%4))));
        vector<int> pool; for(int x=lo;x<=hi;x++)pool.push_back(x);
        if((int)pool.size()<A){ for(int i=0;i<A;i++)D.push_back(1+i); }
        else { for(int i=0;i<A;i++){int j=i+(int)(rnd()%(pool.size()-i)); swap(pool[i],pool[j]); D.push_back(pool[i]);} }
      }
      else if(shape==3){ for(int i=1;i<=A;i++)D.push_back(i); }
      else { int d=1+(int)(rnd()%max(1,(tau-2)/max(1,A)));
        for(int i=0;i<A;i++){ int x=1+i*d; if(x>=tau-1)break; D.push_back(x);} }
      sort(D.begin(),D.end()); D.erase(unique(D.begin(),D.end()),D.end()); if(D.empty())continue;
      auto inv=compute_fast(m,D,q,rho); if(!inv.ok)continue; valid++;
      if(inv.W<0){wneg++;}
      if(inv.Wf<0){wfneg++; minWwf=min(minWwf,inv.W);}
      if(inv.W==0)weq++; minW=min(minW,inv.W);
      long long n=(long long)inv.A+1;
      long long N2=n*(n-1)/2; // N2 = binom(A+1,2) = binom(n,2)
      long long N3=(long long)inv.A*(inv.A+1)*(inv.A+2)/6;
      long long den=N3-inv.alpha[3]+N2;
      if(den>0){ denok++;
        long long num=(N2-inv.alpha[2])*(long long)inv.A;
        if((__int128)num*bestRden > (__int128)bestRnum*den){bestRnum=num;bestRden=den;}
        if(inv.Wf<0 && (__int128)num*bestRdenWf > (__int128)bestRnumWf*den){bestRnumWf=num;bestRdenWf=den;}
      }
    }
    cout<<"RANDOM trials="<<trials<<" seed="<<seed<<" valid="<<valid<<" wneg="<<wneg<<" weq="<<weq<<" wfneg="<<wfneg
        <<" minW="<<minW<<" minW_wfneg="<<(wfneg?minWwf:LLONG_MAX)<<" denok="<<denok
        <<" maxRatio="<<bestRnum<<"/"<<bestRden<<" maxRatio_wfneg="<<bestRnumWf<<"/"<<bestRdenWf<<"\n";
    return wneg==0?0:2;
  }
  if(mode=="high"){
    int Tmax=atoi(argv[2]), Rmax=atoi(argv[3]);
    long long cases=0,wneg=0,n8cases=0,viol=0; long long minW=LLONG_MAX,minP=LLONG_MAX;
    for(int tau=2;tau<=Tmax;tau++){
      int lo=(tau+1)/2, hi=tau-2;
      if(lo>hi) continue;
      int len=hi-lo+1;
      for(int mask=1;mask<(1<<len);mask++){
        vector<int> D; for(int i=0;i<len;i++) if(mask>>i&1) D.push_back(lo+i);
        int n=(int)D.size()+1;
        // D distinct pair sums (with repetition)
        vector<int> ps;
        for(size_t i=0;i<D.size();i++) for(size_t j=i;j<D.size();j++) ps.push_back(D[i]+D[j]);
        sort(ps.begin(),ps.end()); ps.erase(unique(ps.begin(),ps.end()),ps.end());
        long long Dcnt=ps.size();
        int Tprime=(tau+1)/2;
        for(int rho=0;rho<=Rmax;rho++){ int m=tau+rho;
          auto inv=compute_fast(m,D,4,rho); if(!inv.ok) continue;
          cases++; if(inv.W<0)wneg++; minW=min(minW,inv.W);
          if(inv.alpha[2]!=0){viol++; cout<<"VIOL alpha2!=0 tau="<<tau<<" D="<<mask<<"\n";}
          if((long long)inv.L < 2LL*n+1+Dcnt){viol++; cout<<"VIOL L bound\n";}
          long long p4=(long long)inv.m-inv.alpha[0]-inv.alpha[1]-inv.alpha[2]-inv.alpha[3]-inv.alpha[4];
          // p4 is inv.pq; check formula
          long long lowerp=(long long)Tprime-n-Dcnt;
          if((long long)inv.pq < lowerp){viol++; cout<<"VIOL p4 bound tau="<<tau<<" rho="<<rho<<" pq="<<inv.pq<<" lower="<<lowerp<<"\n";}
          long long P=max((long long)n,(long long)Tprime-Dcnt)*(2LL*n+1+Dcnt);
          if(n>=8){ n8cases++;
            if(P < 4LL*tau){viol++; cout<<"VIOL P bound n="<<n<<" tau="<<tau<<" D="<<Dcnt<<"\n";}
            if(inv.W<0){viol++; cout<<"VIOL Wneg high n="<<n<<" tau="<<tau<<" rho="<<rho<<"\n";}
            minP=min(minP,P);
          }
        }
      }
    }
    cout<<"HIGH tau<="<<Tmax<<" rho<="<<Rmax<<" cases="<<cases<<" n>=8cases="<<n8cases<<" wneg="<<wneg<<" minW="<<minW<<" violations="<<viol<<"\n";
    return (wneg==0&&viol==0)?0:2;
  }
  cerr<<"unknown mode\n"; return 1;
}
