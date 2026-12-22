#include <bits/stdc++.h>
using namespace std;
long long combll(int n,int r){ if(r<0||r>n) return 0; long long v=1; for(int i=0;i<r;i++) v=v*(n-i)/(i+1); return v; }
long long Bfun(int q,int n){ long long best=LLONG_MAX; for(int k=1;k<=q;k++){ long long v=(long long)(q-k)*(1LL*n*n-combll(n+k-1,k)); best=min(best,v);} return best; }
long long Phifun(int q,int n){ return 1LL*n*n-combll(n+q-2,q-1); }
long long Rfun(int q,int n){ long long best=LLONG_MAX; for(int k=3;k<=q;k++) best=min(best,(long long)(q-k)*(n-combll(n+k-1,k))); return best; }
struct Stat{ long long cnt=0; long long minW0r=LLONG_MAX; long long minW0=LLONG_MAX; long long minSlack=LLONG_MAX; int argm=0; vector<int> argk; vector<int> argpj; };
int Qmax;
void run_m(int M, map<pair<int,int>,Stat>& st){
    vector<int> k(M,0);
    function<void(int)> rec=[&](int i){
        if(i==M){
            int q=0; for(int r=1;r<M;r++) q=max(q,k[r]);
            if(q<4||q>Qmax) return;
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
            long long slack=W0r+1LL*n*Lp-Bfun(q,n);
            auto &s=st[{q,n}]; s.cnt++;
            if(W0r<s.minW0r){ s.minW0r=W0r; s.minW0=W0; s.argm=M; s.argk=k; s.argpj.assign(pj.begin(),pj.begin()+q); }
            else if(W0r==s.minW0r && W0<s.minW0){ s.minW0=W0; }
            if(slack<s.minSlack) s.minSlack=slack;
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
    Qmax=argc>2?atoi(argv[2]):10;
    map<pair<int,int>,Stat> st;
    for(int M=2;M<=Mmax;M++) run_m(M,st);
    cout<<"# cumulative Kunz enumeration m=2.."<<Mmax<<", depth q<= "<<Qmax<<"\n";
    for(auto &it:st){
        auto [q,n]=it.first; auto &s=it.second;
        cout<<"q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" minW0_minus_rho="<<s.minW0r<<" minW0="<<s.minW0
            <<" minSlackTheoremA="<<s.minSlack<<" B="<<Bfun(q,n)<<" Phi="<<Phifun(q,n)<<" R="<<Rfun(q,n)
            <<" argm="<<s.argm<<" argk="; for(int x:s.argk) cout<<x<<","; cout<<" argpj="; for(int x:s.argpj) cout<<x<<",";
        cout<<"\n";
    }
}
