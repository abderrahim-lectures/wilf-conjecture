// Enumerate Kunz vectors m<=M, depth q in [Qmin,Qmax], compute
// min over non-concentrated (Lp>=1) of W0-rho+n*Lp-Phi_q(n).
#include <bits/stdc++.h>
using namespace std;
long long combll(int n,int r){ if(r<0||r>n)return 0; long long v=1; for(int i=0;i<r;i++) v=v*(n-i)/(i+1); return v; }
long long Phifun(int q,int n){ return 1LL*n*n-combll(n+q-2,q-1); }
int Qmin,Qmax;
struct Stat{ long long cnt=0,minNon=LLONG_MAX,minConc=LLONG_MAX,minNonW=LLONG_MAX,minConcW=LLONG_MAX; int mNon=0,pnon=0,mConc=0; long long violNon=0; };
void run_m(int M, map<pair<int,int>,Stat>& st){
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
            long long Lp=0; for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
            long long shift=W0r+1LL*n*Lp-Phifun(q,n);
            long long W0=W0r+rho;
            auto &s=st[{q,n}]; s.cnt++;
            if(Lp==0){ if(shift<s.minConc){s.minConc=shift; s.mConc=M;} if(W0<s.minConcW) s.minConcW=W0; }
            else { if(shift<s.minNon){s.minNon=shift; s.mNon=M; s.pnon=0;} if(shift<0) s.violNon++; if(W0<s.minNonW) s.minNonW=W0; }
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
    int Mmax=argc>1?atoi(argv[1]):8;
    Qmin=argc>2?atoi(argv[2]):10;
    Qmax=argc>3?atoi(argv[3]):12;
    map<pair<int,int>,Stat> st;
    for(int M=2;M<=Mmax;M++) run_m(M,st);
    for(auto &it:st){
        auto [q,n]=it.first; auto &s=it.second;
        cout<<"q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" minShiftNonPhi="<<s.minNon<<" (m="<<s.mNon<<") minShiftConcPhi="<<s.minConc<<" (m="<<s.mConc<<") minW0Non="<<s.minNonW<<" minW0Conc="<<s.minConcW<<" violNon="<<s.violNon<<"\n";
    }
    return 0;
}
