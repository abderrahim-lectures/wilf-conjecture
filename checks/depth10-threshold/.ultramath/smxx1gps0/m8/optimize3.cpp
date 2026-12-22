#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int Q,N,S,D=1000;
ll eval(const vector<int>& w, int A, const vector<int>& B){
    int L=0; for(int x:w) L+=x;
    ll tot=1LL*N*(N-1)*(Q-1) - 1LL*N*L;
    int s=w.size();
    function<void(int,int,int,int)> rec=[&](int idx,int r,int W,int esum){
        if(idx==s){
            if(r>=2){
                int E=(r-1)*A + esum;
                int e=E/D;
                int j=W+1+e;
                if(j<=Q) tot += 1LL*N*(Q-j)-Q;
            }
            return;
        }
        for(int nu=0; r+nu<=Q+1; nu++){
            int W2=W+nu*w[idx];
            if(W2>Q+1) break;
            rec(idx+1,r+nu,W2,esum+nu*B[idx]);
        }
    };
    rec(0,0,0,0);
    return tot;
}
int main(int argc,char**argv){
    Q=argc>1?atoi(argv[1]):11;
    N=argc>2?atoi(argv[2]):4;
    int trials=argc>3?atoi(argv[3]):300;
    S=N-1;
    mt19937_64 rng(424242+Q*100+N);
    ll globalbest=LLONG_MAX; vector<int> gw,gB; int gA=0;
    vector<int> w(S);
    function<void(int,int)> prof=[&](int idx,int lo){
        if(idx==S){
            bool all0=true; for(int x:w) if(x>0) all0=false;
            if(all0) return;
            ll local=LLONG_MAX; int lA=0; vector<int> lB(S);
            // deterministic symmetric seeds: s in [0,1], A small, B_l ~ (s - A/D)*D
            for(int is=1; is<=200; is++){
                double s=is/201.0;
                for(int A: {1,2,3,5,10,20,40}){
                    vector<int> B(S,0); bool ok=true;
                    for(int l=0;l<S;l++){
                        int bl=(int)floor((s - (double)A/D)*D);
                        if(w[l]==0){ if(bl<=D-A) bl=D-A+1; }
                        bl=max(0,min(D-1,bl)); B[l]=bl;
                        if(w[l]==0 && B[l]<=D-A) ok=false;
                    }
                    if(!ok) continue;
                    ll v=eval(w,A,B);
                    if(v<local){local=v;lA=A;lB=B;}
                }
            }
            for(int t=0;t<trials;t++){
                int A=1+rng()%(D-1);
                vector<int> B(S);
                for(int l=0;l<S;l++){
                    int loB=(w[l]==0)?(D-A+1):0;
                    if(loB>=D) B[l]=D-1; else B[l]=loB+rng()%(D-loB);
                }
                ll v=eval(w,A,B);
                if(v<local){local=v;lA=A;lB=B;}
            }
            // local descent
            for(int iter=0;iter<300;iter++){
                bool imp=false;
                for(int da: {-10,-5,-2,-1,1,2,5,10}){
                    int A2=lA+da; if(A2<1||A2>=D) continue;
                    bool ok=true; for(int l=0;l<S;l++) if(w[l]==0 && lB[l]<=D-A2) ok=false;
                    if(!ok) continue;
                    ll v=eval(w,A2,lB);
                    if(v<local){local=v;lA=A2;imp=true;}
                }
                for(int l=0;l<S;l++) for(int db: {-10,-5,-2,-1,1,2,5,10}){
                    int b2=lB[l]+db; if(b2<0||b2>=D) continue;
                    if(w[l]==0 && b2<=D-lA) continue;
                    auto B2=lB; B2[l]=b2;
                    ll v=eval(w,lA,B2);
                    if(v<local){local=v;lB=B2;imp=true;}
                }
                if(!imp) break;
            }
            if(local<globalbest){globalbest=local;gw=w;gA=lA;gB=lB;
                auto C=[&](int a,int b){ if(b<0||b>a) return 0LL; ll v=1; for(int i=0;i<b;i++) v=v*(a-i)/(i+1); return v; };
                cout<<"new q="<<Q<<" n="<<N<<" best="<<globalbest<<" (formula "<<(N-C(N+Q-2,Q-1))<<") w="; for(int x:w) cout<<x<<","; cout<<" A="<<lA<<" B="; for(int x:lB) cout<<x<<","; cout<<"\n";
            }
            return;
        }
        for(int v=lo; v<=Q-2; v++){ w[idx]=v; prof(idx+1,v); }
    };
    prof(0,0);
    cout<<"FINAL q="<<Q<<" n="<<N<<" best="<<globalbest<<" w="; for(int x:gw) cout<<x<<","; cout<<" A="<<gA<<" B="; for(int x:gB) cout<<x<<","; cout<<"\n";
}
