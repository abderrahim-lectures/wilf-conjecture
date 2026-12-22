#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
ll combll(int n,int r){ if(r<0||r>n) return 0; ll v=1; for(int i=0;i<r;i++) v=v*(n-i)/(i+1); return v; }
int Qmax;
struct Stat{ ll cnt=0, minW0r=LLONG_MAX, minW0=LLONG_MAX; int am=0; vector<int> apj; };
int main(int argc,char**argv){
    int Mmax=argc>1?atoi(argv[1]):8; Qmax=argc>2?atoi(argv[2]):12;
    map<pair<int,int>,Stat> st; // nonconcentrated only
    map<pair<int,int>,Stat> stc; // concentrated
    for(int M=2; M<=Mmax; M++){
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
                ll genus=0; for(int r=1;r<M;r++) genus+=(w[r]-r)/M;
                ll L=c-genus;
                ll W0r=1LL*n*L-1LL*q*(M-pq);
                ll W0=W0r+rho;
                bool conc=true; for(int j=2;j<q;j++) if(pj[j]>0) conc=false;
                auto &s=(conc?stc:st)[{q,n}]; s.cnt++;
                if(W0r<s.minW0r){ s.minW0r=W0r; s.minW0=W0; s.am=M; s.apj.assign(pj.begin(),pj.begin()+q); }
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
    cout<<"# m<= "<<Mmax<<" q<= "<<Qmax<<" nonconcentrated minima\n";
    for(auto &it:st){ auto [q,n]=it.first; auto&s=it.second;
        ll formula = n - combll(n+q-2,q-1);
        cout<<"q="<<q<<" n="<<n<<" cnt="<<s.cnt<<" minW0rho="<<s.minW0r<<" formula="<<formula<<" diff="<<(s.minW0r-formula)<<" m="<<s.am<<" p="; for(int x:s.apj) cout<<x<<","; cout<<"\n";
    }
}
