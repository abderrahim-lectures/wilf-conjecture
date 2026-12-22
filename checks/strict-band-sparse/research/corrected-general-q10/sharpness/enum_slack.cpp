#include <bits/stdc++.h>
using namespace std;
long long comb(int n,int r){ if(r<0||r>n) return 0; long long v=1; for(int i=0;i<r;i++){ v=v*(n-i)/(i+1);} return v; }
long long Bfun(int q,int n){ long long best=LLONG_MAX; for(int k=1;k<=q;k++){ long long v=(long long)(q-k)*(1LL*n*n - comb(n+k-1,k)); best=min(best,v);} return best; }
int M,Qmax;
vector<int> kk;
struct Stat{ long long cnt=0; long long minSlack=LLONG_MAX; long long minW0r=LLONG_MAX; vector<int> arg; int argm=0; long long eq=0; };
map<pair<int,int>,Stat> st;
int main(int argc,char**argv){
    M=atoi(argv[1]); Qmax=argc>2?atoi(argv[2]):12;
    kk.assign(M,0);
    function<void(int)> rec=[&](int i){
        if(i==M){
            int maxk=0; for(int r=1;r<M;r++) maxk=max(maxk,kk[r]);
            int q=maxk; if(q<4) return;
            int imax=0; for(int r=1;r<M;r++) if(kk[r]==q) imax=max(imax,r);
            int rho=M-1-imax;
            int c=q*M-rho;
            vector<int> w(M); for(int r=1;r<M;r++) w[r]=r+M*kk[r];
            int lim=c+M;
            vector<char> inX(lim+1,0); for(int r=1;r<M;r++) inX[w[r]]=1;
            vector<char> dec(M,0);
            for(int j=1;j<M;j++) for(int l=j;l<M;l++){ int s=w[j]+w[l]; if(s<=lim&&inX[s]){ int r=s%M; if(r>0&&w[r]==s) dec[r]=1; } }
            vector<int> P; P.push_back(M); for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
            int n=0,pq=0; vector<int> pj(q+1,0);
            for(int pp:P){ if(pp<c){ n++; int lvl=(pp+rho)/M; if(lvl>=0&&lvl<=q) pj[lvl]++; } else pq++; }
            long long g=0; for(int r=1;r<M;r++) g+=(w[r]-r)/M;
            long long L=c-g;
            long long W0r=(long long)n*L-(long long)q*(M-pq);
            long long Lp=0; for(int j=1;j<q;j++) Lp+=(long long)(j-1)*pj[j];
            long long slack=W0r+(long long)n*Lp - Bfun(q,n);
            auto &s=st[{q,n}]; s.cnt++;
            if(slack<s.minSlack){s.minSlack=slack;s.arg=kk;s.argm=M;s.minW0r=W0r;}
            if(slack==0) s.eq++;
            return;
        }
        for(int v=1;v<=Qmax;v++){
            kk[i]=v; bool ok=true;
            for(int a=1;a<=i/2;a++) if(kk[a]+kk[i-a]<v){ok=false;break;}
            if(ok) for(int a=1;a<=i;a++) if(a+i>=M && kk[a]+kk[i]+1<kk[a+i-M]){ok=false;break;}
            if(ok) rec(i+1);
        }
        kk[i]=0;
    };
    rec(1);
    for(auto &it:st){
        auto [q,n]=it.first; auto &s=it.second;
        if(q>=7 && n>=2 && q<=12 && n<=10)
        cout<<"q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" minSlack="<<s.minSlack<<" eq="<<s.eq<<" minW0r="<<s.minW0r<<" B="<<Bfun(q,n)<<" m="<<s.argm<<" k=";
        if(q>=7&&n>=2&&q<=12&&n<=10){ for(int r=1;r<M;r++) cout<<s.arg[r]<<","; cout<<"\n"; }
    }
}
