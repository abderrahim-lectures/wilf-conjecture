#include <bits/stdc++.h>
using namespace std;
long long combll(int n,int r){ if(r<0||r>n) return 0; long long v=1; for(int i=0;i<r;i++) v=v*(n-i)/(i+1); return v; }
long long Bfun(int q,int n){ long long best=LLONG_MAX; for(int k=1;k<=q;k++){ long long v=(long long)(q-k)*(1LL*n*n-combll(n+k-1,k)); best=min(best,v);} return best; }
long long Phifun(int q,int n){ return 1LL*n*n-combll(n+q-2,q-1); }
long long Rfun(int q,int n){ long long best=LLONG_MAX; for(int k=3;k<=q;k++) best=min(best,(long long)(q-k)*(n-combll(n+k-1,k))); return best; }
struct Stat{
  long long cnt=0, cnt_conc=0;
  long long minAll=LLONG_MAX, minNon=LLONG_MAX, minConc=LLONG_MAX;
  int mAll=0, mNon=0, mConc=0;
  int rhoAll=0, rhoNon=0, rhoConc=0;
  long long W0All=0,W0Non=0,W0Conc=0;
  vector<int> pAll,pNon,pConc;
  long long argkNon[32]={0}, argkAll[32]={0}, argkConc[32]={0};
};
int Qmin,Qmax;
void run_m(int M, map<pair<int,int>,Stat>& st, map<uint64_t,array<long long,6>>& profmin, int Nmax){
    vector<int> k(M,0);
    function<void(int)> rec=[&](int i){
        if(i==M){
            int q=0; for(int r=1;r<M;r++) q=max(q,k[r]);
            if(q<Qmin||q>Qmax) return;
            int imax=0; for(int r=1;r<M;r++) if(k[r]==q) imax=max(imax,r);
            int rho=M-1-imax; int c=q*M-rho;
            vector<int> w(M); for(int r=1;r<M;r++) w[r]=r+M*k[r];
            int lim=c+M;
            vector<char> inX(lim+1,0); for(int r=1;r<M;r++) inX[w[r]]=1;
            vector<char> dec(M,0);
            for(int j=1;j<M;j++) for(int l=j;l<M;l++){ int s=w[j]+w[l]; if(s<=lim&&inX[s]){ int rr=s%M; if(rr>0&&w[rr]==s) dec[rr]=1; } }
            vector<int> P; P.push_back(M); for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
            int n=0,pq=0; vector<int> pj(q+1,0);
            for(int pp:P){ if(pp<c){ n++; int lvl=(pp+rho)/M; if(lvl>=1&&lvl<=q) pj[lvl]++; } else pq++; }
            if(n<1) return;
            long long genus=0; for(int r=1;r<M;r++) genus+=(w[r]-r)/M;
            long long L=c-genus;
            long long W0r=1LL*n*L-1LL*q*(M-pq);
            long long W0=W0r+rho;
            long long Lp=0; for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
            auto &s=st[{q,n}]; s.cnt++;
            bool conc = (Lp==0);
            if(W0r<s.minAll){ s.minAll=W0r; s.mAll=M; s.rhoAll=rho; s.W0All=W0; s.pAll.assign(pj.begin()+1,pj.begin()+q); memcpy(s.argkAll,k.data(),sizeof(long long)*min(32,M)); }
            if(conc){ s.cnt_conc++; if(W0r<s.minConc){ s.minConc=W0r; s.mConc=M; s.rhoConc=rho; s.W0Conc=W0; s.pConc.assign(pj.begin()+1,pj.begin()+q); memcpy(s.argkConc,k.data(),sizeof(long long)*min(32,M)); } }
            else { if(W0r<s.minNon){ s.minNon=W0r; s.mNon=M; s.rhoNon=rho; s.W0Non=W0; s.pNon.assign(pj.begin()+1,pj.begin()+q); memcpy(s.argkNon,k.data(),sizeof(long long)*min(32,M)); } }
            if(n<=Nmax){
                uint64_t key=((uint64_t)q<<56) | ((uint64_t)n<<48);
                for(int j=1;j<q && j<=11;j++) key |= ((uint64_t)(pj[j]&0xF)) << (4*(j-1));
                auto &ar=profmin[key];
                if(ar[1]==0 || W0r<ar[0]){
                    ar[0]=W0r; ar[1]=1; ar[2]=M; ar[3]=rho;
                    long long enc=0;
                    for(int r=1;r<M && r<=15;r++) enc |= ((long long)(k[r]&0xF)) << (4*(r-1));
                    ar[4]=enc;
                }
            }
            return;
        }
        for(int v=1;v<=Qmax;v++){
            k[i]=v; bool ok=true;
            for(int a=1;a<=i/2;a++) if(k[a]+k[i-a]<v){ok=false;break;}
            if(ok) for(int a=1;a<=i;a++) if(a+i>=M && k[a]+k[i]+1<k[a+i-M]){ok=false;break;}
            if(ok) rec(i+1);
        }
        k[i]=0;
    };
    rec(1);
}
int main(int argc,char**argv){
    int Mmax=argc>1?atoi(argv[1]):10;
    Qmin=argc>2?atoi(argv[2]):10;
    Qmax=argc>3?atoi(argv[3]):12;
    int Nmax=argc>4?atoi(argv[4]):4;
    map<pair<int,int>,Stat> st;
    map<uint64_t,array<long long,6>> profmin;
    for(int M=2;M<=Mmax;M++) run_m(M,st,profmin,Nmax);
    cout<<"# cumulative Kunz m=2.."<<Mmax<<", q="<<Qmin<<".."<<Qmax<<"\n";
    for(auto &it:st){
        auto [q,n]=it.first; auto &s=it.second;
        cout<<"SPLIT q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" cnt_conc="<<s.cnt_conc
            <<" minAll="<<s.minAll<<" mAll="<<s.mAll<<" rhoAll="<<s.rhoAll
            <<" minNon="<<s.minNon<<" mNon="<<s.mNon<<" rhoNon="<<s.rhoNon
            <<" minConc="<<s.minConc<<" mConc="<<s.mConc<<" rhoConc="<<s.rhoConc
            <<" pNon="; for(int x:s.pNon) cout<<x<<","; 
        cout<<" pConc="; for(int x:s.pConc) cout<<x<<",";
        cout<<"\n";
    }
    // profile minima output
    ofstream pf("profmin.txt");
    for(auto &it:profmin){
        uint64_t key=it.first; int q=(key>>56)&0xFF; int n=(key>>48)&0xFF;
        vector<int> p(q-1); for(int j=1;j<q;j++) p[j-1]=(key>>(4*(j-1)))&0xF;
        auto &ar=it.second;
        pf<<"PROF q="<<q<<" n="<<n<<" p=";
        for(int j=0;j<q-1;j++) pf<<p[j]<<(j+1<q-1?",":"");
        pf<<" minW0r="<<ar[0]<<" m="<<ar[2]<<" rho="<<ar[3]<<" kunz="<<hex<<(unsigned long long)ar[4]<<dec<<"\n";
    }
    cerr<<"profiles recorded: "<<profmin.size()<<"\n";
}
