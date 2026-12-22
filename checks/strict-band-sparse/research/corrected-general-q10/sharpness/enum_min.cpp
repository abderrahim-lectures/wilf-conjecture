#include <bits/stdc++.h>
using namespace std;
int M, Qmax;
vector<int> k;
// stats per (q,n)
struct Stat { long long cnt=0; long long minW0r=LLONG_MAX; long long minW0=LLONG_MAX; vector<int> arg; int argm=0; };
map<pair<int,int>, Stat> stats;
map<tuple<int,int,vector<int>>, long long> minByProfile; // maybe huge; skip
int main(int argc,char**argv){
    M=atoi(argv[1]); Qmax=argc>2?atoi(argv[2]):10;
    k.assign(M,0);
    vector<int> w(M);
    function<void(int)> rec = [&](int i){
        if(i==M){
            // compute invariants
            int maxk=0; for(int r=1;r<M;r++) maxk=max(maxk,k[r]);
            int q=maxk;
            if(q<4) return; // focus
            int imax=0; for(int r=1;r<M;r++) if(k[r]==q) imax=max(imax,r);
            int c=q*M - (M-1-imax); // qm-rho, rho=m-1-imax
            int rho=M-1-imax;
            // w
            for(int r=1;r<M;r++) w[r]=r+M*k[r];
            // decomposable: w_i = w_j + w_l (j,l>=1). Use array by value
            // w values <= M-1 + M*Qmax
            int Wmax=M-1+M*Qmax;
            vector<char> inX(Wmax+1,0);
            for(int r=1;r<M;r++) inX[w[r]]=1;
            vector<char> dec(M,0);
            for(int j=1;j<M;j++) for(int l=j;l<M;l++){
                int s=w[j]+w[l];
                if(s<=Wmax && inX[s]){
                    // find residue? s%M, and s equals some w_r
                    int r=s%M; if(r>0 && w[r]==s) dec[r]=1;
                }
            }
            vector<int> P; P.push_back(M);
            for(int r=1;r<M;r++) if(!dec[r]) P.push_back(w[r]);
            sort(P.begin(),P.end());
            int genus=0; for(int r=1;r<M;r++) genus+=k[r];
            int L=c-genus;
            int n=0,pq=0;
            vector<int> pj(q+1,0);
            int Lp=0;
            for(int pp:P){
                if(pp<c){ n++; int lvl=(pp+rho)/M; if(lvl>=1 && lvl<=q) pj[lvl]++; }
                else pq++;
            }
            for(int j=1;j<q;j++) Lp+=(j-1)*pj[j];
            long long dq=M-pq;
            long long W0r=(long long)n*L - (long long)q*dq;
            long long W0=W0r+rho;
            auto &st=stats[{q,n}];
            st.cnt++;
            if(W0r<st.minW0r){ st.minW0r=W0r; st.minW0=W0; st.arg=k; st.argm=M; }
            else if(W0r==st.minW0r && W0<st.minW0) st.minW0=W0;
            return;
        }
        for(int v=1;v<=Qmax;v++){
            k[i]=v; bool ok=true;
            int im=i;
            for(int a=1;a<=im/2;a++) if(k[a]+k[im-a]<v){ok=false;break;}
            if(ok) for(int a=1;a<=im;a++) if(a+im>=M && k[a]+k[im]+1<k[a+im-M]){ok=false;break;}
            if(ok) rec(i+1);
        }
        k[i]=0;
    };
    rec(1);
    for(auto &it:stats){
        auto [q,n]=it.first; auto &st=it.second;
        cout<<"q="<<q<<" n="<<n<<" cnt="<<st.cnt<<" minW0-rho="<<st.minW0r<<" minW0="<<st.minW0<<" m="<<st.argm<<" k=";
        for(int r=1;r<M;r++) cout<<st.arg[r]<<",";
        cout<<"\n";
    }
}
